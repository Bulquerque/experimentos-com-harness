import Coordinates
import MarkCycles
import Restore
import Caps
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
open FourPacking
variable {V : Type}
noncomputable def Line.idx {H : Simple V} {n} (p : Line H n) {x} (h : p.Has x) : Fin (n+1) :=
  ⟨Classical.choose h,Nat.lt_succ_of_le (Classical.choose_spec h).1⟩
theorem Line.idx_ok {H : Simple V} {n} (p : Line H n) {x} (h : p.Has x) : p.pt (p.idx h).val=x :=
  (Classical.choose_spec h).2
theorem Line.idx_eq {H : Simple V} {n} (p : Line H n) {x} (h : p.Has x) {i} (hi : i≤n)
    (eq : x=p.pt i) : (p.idx h).val=i :=
  p.nodeq (Nat.le_of_lt_succ (p.idx h).isLt) hi ((p.idx_ok h).trans eq)

def Line.Circular {H : Simple V} {n} (p : Line H n) := 2≤n ∧ H.adj (p.pt 0) (p.pt n)
theorem line_walk {H : Simple V} {n} (p : Line H n) (a d : Nat) (bd : a+d≤n) :
    Walk H d (p.pt a) (p.pt (a+d)) := by
  induction d generalizing a with
  | zero => exact .nil _
  | succ d ih =>
    have w := Walk.cons (p.step (i:=a) (by omega)) (ih (a+1) (by omega))
    simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1 d] using w

theorem walk_append_one {H : Simple V} {x y z k} (w : Walk H k x y) (e : H.adj y z) :
    Walk H (k+1) x z := by
  induction w with
  | nil => exact .cons e (.nil _)
  | cons a _ h => exact .cons a (h e)
theorem invert_walk {H : Simple V} {x y k} (w : Walk H k x y) : Walk H k y x := by
  induction w with
  | nil => exact .nil _
  | cons e _ h => exact walk_append_one h (H.symm e)

theorem line_interval {H : Simple V} {n} (p : Line H n) {i j : Fin (n+1)} (ij : i.val≤j.val) :
    Walk H (j.val-i.val) (p.pt i.val) (p.pt j.val) := by
  have he : i.val+(j.val-i.val)=j.val := by omega
  have w := line_walk p i.val (j.val-i.val) (by rw [he];exact Nat.le_of_lt_succ j.isLt)
  rwa [he] at w

theorem forward_cycle_map {H : Simple V} {n} (p : Line H n) (cl : p.Circular)
    {i j : Fin (n+1)} (e : (cycleGraph (n+1)).adj i j) : H.adj (p.pt i.val) (p.pt j.val) := by
  obtain ⟨_,c⟩ := e
  have hi:=i.isLt;have hj:=j.isLt
  rcases c with a|a|⟨a,b⟩|⟨a,b⟩
  · have E := p.step (i:=i.val) (by omega);rwa [a] at E
  · have E := H.symm (p.step (i:=j.val) (by omega));rwa [a] at E
  · have a' : i.val=n := by omega
    rw [a',b];exact H.symm cl.2
  · have a' : j.val=n := by omega
    rw [a',b];exact cl.2

theorem to_interval_adj {H : Simple V} {n} (p : Line H n) (D : ∀ u, ¬Branch H u)
    {i j : Fin (n+1)} (e : H.adj (p.pt i.val) (p.pt j.val)) (noc : ¬p.Circular) :
    (pathGraph (n+1)).adj i j := by
  have hi:=i.isLt;have hj:=j.isLt
  rcases edges_on_line D p (by omega) (by omega) e with a|a|⟨a,b⟩|⟨a,b⟩
  · exact Or.inl a
  · exact Or.inr a
  · by_cases small : n<2
    · have ne : i.val≠j.val := by intro eq;rw [eq] at e;exact H.loopless _ e
      dsimp [pathGraph];omega
    · exact (noc ⟨by omega,by simpa only [a,b] using e⟩).elim
  · by_cases small : n<2
    · have ne : i.val≠j.val := by intro eq;rw [eq] at e;exact H.loopless _ e
      dsimp [pathGraph];omega
    · exact (noc ⟨by omega,by simpa only [a,b] using H.symm e⟩).elim

theorem to_circular_adj {H : Simple V} {n} (p : Line H n) (D : ∀ u, ¬Branch H u)
    {i j : Fin (n+1)} (e : H.adj (p.pt i.val) (p.pt j.val)) : (cycleGraph (n+1)).adj i j := by
  have hi:=i.isLt;have hj:=j.isLt
  refine ⟨fun eq => by subst j;exact H.loopless _ e,?_⟩
  rcases edges_on_line D p (by omega) (by omega) e with a|a|⟨a,b⟩|⟨a,b⟩ <;> omega

variable {G : Simple V}
theorem cap_at_end {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    {i : Nat} (hi : i≤n) (cap : CapSite G (p.pt i)) : i=0 ∨ i=n := by
  by_cases left : i=0;exact Or.inl left
  by_cases right : i=n;exact Or.inr right
  have a := p.step (i:=i-1) (by omega)
  have e : i-1+1=i := by omega
  rw [e] at a
  have same := cap_degone deg sat cap ((Axis G).symm a) (p.step (i:=i) (by omega))
  have := p.nodeq (by omega) (by omega) same;omega

theorem no_caps_in_cycle {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (cl : p.Circular) {i : Nat} (hi : i≤n) : ¬CapSite G (p.pt i) := by
  intro cap;have hn := cl.1
  rcases cap_at_end p deg sat hi cap with first|last
  · subst i
    have E := cap_degone deg sat cap (p.step (i:=0) (by omega)) cl.2
    have := p.nodeq (by omega) (by omega) E;omega
  · subst i
    have a := p.step (i:=n-1) (by omega)
    have b : n-1+1=n := by omega
    rw [b] at a
    have E := cap_degone deg sat cap ((Axis G).symm a) ((Axis G).symm cl.2)
    have := p.nodeq (by omega) (by omega) E;omega

def onMark {n} (p : Line (Axis G) n) (i : Fin (n+1)) := Mark (trimmed G) (p.pt i.val)

theorem line_marks {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G) :
    ∀ i j, onMark p i → onMark p j → i.val<j.val → i.val+4≤j.val := by
  intro i j mi mj lt
  have hi:=i.isLt;have hj:=j.isLt
  have ne : p.pt i.val ≠ p.pt j.val := by intro E;have := p.nodeq (by omega) (by omega) E;omega
  have B := marked_separation (trimmed_subcubic deg) (trimmed_zeroSat sat) mi mj ne
    (line_interval p (Nat.le_of_lt lt))
  omega

theorem line_cycle_pack {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (cl : p.Circular) : ∃ c, Packing (cycleGraph (n+1)) c ∧ ∀ i, onMark p i → c i=1 := by
  apply color_marked_cycle (by have := cl.1;omega)
  intro i j k ne mi mj w
  have hi:=i.isLt;have hj:=j.isLt
  have nd : p.pt i.val≠p.pt j.val := fun eq => ne (Fin.ext (p.nodeq (by omega) (by omega) eq))
  exact marked_separation (trimmed_subcubic deg) (trimmed_zeroSat sat) mi mj nd
    (homWalk (fun t : Fin (n+1) => p.pt t.val) (forward_cycle_map p cl) w)

noncomputable def leftFlag {n} (p : Line (Axis G) n) : Bool := decide (CapSite G (p.pt 0))
noncomputable def rightFlag {n} (p : Line (Axis G) n) : Bool := decide (0<n ∧ CapSite G (p.pt n))
theorem line_cap_pack {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G) :
    ∃ c, Packing (Caps.capAxis (n+1) (leftFlag p) (rightFlag p)) c ∧
      ∀ i, onMark p i → c (.inl i)=1 := by
  apply Caps.path_caps_packing (by omega) _ _ _ (line_marks p deg sat)
  · intro l i pi
    have C : CapSite G (p.pt 0) := of_decide_eq_true l
    exact cap_mark_sep deg sat C pi (by simpa using (line_walk p 0 i.val (by have := i.isLt;omega)))
  · intro r i pi
    obtain ⟨_,C⟩ : 0<n ∧ CapSite G (p.pt n) := of_decide_eq_true r
    have hi:=i.isLt
    have B := cap_mark_sep deg sat C pi (invert_walk (line_interval (i:=i) (j:=⟨n,by omega⟩) p (by dsimp;omega)))
    dsimp at B;omega
  · intro l r
    have C : CapSite G (p.pt 0) := of_decide_eq_true l
    obtain ⟨hn,C'⟩ : 0<n ∧ CapSite G (p.pt n) := of_decide_eq_true r
    by_cases h : n=1
    · subst n;exact (cap_noadj sat C C' (p.step (i:=0) (by omega))).elim
    · omega
end Packing.Graph

