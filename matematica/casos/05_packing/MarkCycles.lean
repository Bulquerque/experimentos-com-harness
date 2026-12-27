import Tiles
set_option autoImplicit false
namespace FourPacking
open Packing.Graph
/-- Marked positions, including the end, may partition a return of fixed length.
This is the list-free version of the gap construction in Tiles.lean. -/
theorem marked_return (n : Nat) (P : Nat → Prop) (hn : 0<n) (last : P (n-1))
    (first : ∀ i, i<n → P i → 3≤i)
    (sep : ∀ i j, i<j → j<n → P i → P j → i+4≤j) :
    ∃ w : Word, w.length=n ∧ run B w=some B ∧ ∀ i (hi : i<w.length), P i → w[i]=1 := by
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases splitMark : ∃ i, i<n-1 ∧ P i
    · obtain ⟨i,hi,pi⟩ := splitMark
      let m := i+1
      have hm : 0<m ∧ m<n := by dsimp [m];omega
      obtain ⟨a,al,ar,am⟩ := ih m hm.2 P hm.1 (by simpa [m]) (fun k hk => first k (by omega))
        (fun k j kj jm => sep k j kj (by omega))
      let Q : Nat → Prop := fun t => P (m+t)
      have qlast : Q (n-m-1) := by
        have e : m+(n-m-1)=n-1 := by omega
        simpa only [Q,e] using last
      have qfirst : ∀ t, t<n-m → Q t → 3≤t := by
        intro t ht qt
        have h := sep i (m+t) (by dsimp [m];omega) (by omega) pi qt
        dsimp [m] at h;omega
      obtain ⟨b,bl,br,bm⟩ := ih (n-m) (by omega) Q (by omega) qlast qfirst (by
        intro u v uv hv pu pv
        have h := sep (m+u) (m+v) (by omega) (by omega) pu pv
        omega)
      refine ⟨a++b,by simp [al,bl];omega,by rw [run_append,ar];exact br,?_⟩
      intro j hj pj
      by_cases ja : j<a.length
      · rw [List.getElem_append_left _ _ ja];exact am j ja pj
      · rw [List.getElem_append_right _ _ (by omega)]
        apply bm
        have : m+(j-a.length)=j := by omega
        simpa only [Q,this] using pj
        simp only [List.length_append] at hj;omega
    · have hlast := first (n-1) (by omega) last
      obtain ⟨w,wl,wr,⟨v,eq⟩⟩ := has_block n (by omega)
      subst w;refine ⟨_,wl,wr,?_⟩
      intro i hi pi
      have ji : i=n-1 := by
        by_cases h : i<n-1
        · exact (splitMark ⟨i,h,pi⟩).elim
        · omega
      have E : i=v.length := by simp at wl;omega
      clear ji;subst i;simp
/-- A path along increasing cycle indices, before taking the closing edge. -/
theorem upwalk {N} (a : Nat) (d : Nat) (bd : a+d<N) :
    Walk (cycleGraph N) d ⟨a,by omega⟩ ⟨a+d,bd⟩ := by
  induction d generalizing a with
  | zero => exact .nil _
  | succ d ih =>
    have e : (cycleGraph N).adj ⟨a,by omega⟩ ⟨a+1,by omega⟩ :=
      ⟨fun E => by have h := congrArg Fin.val E;dsimp at h;omega,Or.inl rfl⟩
    have W := Walk.cons e (ih (a+1) (by omega))
    simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1 d] using W

theorem cycle_forward {N} (i j : Fin N) (h : i.val≤j.val) :
    Walk (cycleGraph N) (j.val-i.val) i j := by
  have he : i.val+(j.val-i.val)=j.val := by omega
  simpa only [he] using upwalk (N:=N) i.val (j.val-i.val) (by rw [he];exact j.isLt)

def shift {N} (k : Nat) (hk : k≤N) (i : Fin N) : Fin N :=
  ⟨if i.val+k<N then i.val+k else i.val+k-N,by have hi := i.isLt; split <;> omega⟩

theorem shift_cancel {N k} (hk : k≤N) (i : Fin N) :
    shift k hk (shift (N-k) (Nat.sub_le ..) i)=i := by
  apply Fin.ext
  have hi := i.isLt
  dsimp [shift]; split <;> split <;> omega

theorem shift_injective {N k} (hk : k≤N) (i j : Fin N) (e : shift k hk i = shift k hk j) :
    i=j := by
  apply Fin.ext
  have hi := i.isLt;have hj := j.isLt
  have eq := congrArg Fin.val e
  dsimp [shift] at eq;split at eq <;> split at eq <;> omega

theorem shift_edge {N k} (hk : k≤N) {i j : Fin N} (e : (cycleGraph N).adj i j) :
    (cycleGraph N).adj (shift k hk i) (shift k hk j) := by
  obtain ⟨n,h⟩ := e
  refine ⟨fun eq => n (shift_injective hk _ _ eq),?_⟩
  have hi := i.isLt; have hj := j.isLt
  dsimp [shift]; rcases h with h|h|⟨h1,h2⟩|⟨h1,h2⟩ <;> split <;> split <;> omega

theorem cycle_color_at_last {N : Nat} (hN : 3≤N) (P : Fin N → Prop)
    (last : P ⟨N-1,by omega⟩)
    (sep : ∀ {i j k}, i≠j → P i → P j → Walk (cycleGraph N) k i j → 4≤k) :
    ∃ c, Packing (cycleGraph N) c ∧ ∀ i, P i → c i = 1 := by
  let a : Fin N := ⟨N-1,by omega⟩
  let z : Fin N := ⟨0,by omega⟩
  have small : ∀ i, P i → i≠a → 3≤i.val := by
    intro i pi ne
    have E : (cycleGraph N).adj a z :=
      ⟨fun e => by have h := congrArg Fin.val e;dsimp [a,z] at h;omega,Or.inr (Or.inr (Or.inl ⟨by dsimp [a];omega,rfl⟩))⟩
    have W := Walk.cons E (cycle_forward z i (Nat.zero_le _))
    have h := sep (Ne.symm ne) last pi W
    dsimp [z] at h;omega
  by_cases few : N<4
  · let c := fun i : Fin N => N-i.val
    refine ⟨c,⟨fun i => by have h := i.isLt;dsimp [c];omega,?_⟩,?_⟩
    · intro u v k ne eq _
      have hu := u.isLt;have hv := v.isLt
      dsimp [c] at eq
      exact (ne (Fin.ext (by omega))).elim
    · intro i pi
      by_cases eq : i=a
      · subst i;dsimp [c,a];omega
      · have h := small i pi eq; have hh := i.isLt;omega
  let T := fun t => ∃ h : t<N, P ⟨t,h⟩
  obtain ⟨w,wl,wr,pin⟩ := marked_return N T (by omega) ⟨by omega,last⟩ (by
    intro t ht pt;obtain ⟨h,p⟩ := pt
    by_cases eq : (⟨t,ht⟩ : Fin N)=a
    · have E := congrArg Fin.val eq;dsimp [a] at E;omega
    · exact small ⟨t,ht⟩ p eq) (by
    intro i j ij hj pi pj
    obtain ⟨hi,p⟩ := pi;obtain ⟨hj',q⟩ := pj
    have w := cycle_forward (⟨i,hi⟩ : Fin N) ⟨j,hj⟩ (by dsimp;omega)
    have t := sep (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) (fun e => by have h:=congrArg Fin.val e;dsimp at h;omega) p q w
    dsimp at t;omega)
  let c := fun i : Fin N => w[i.val]'(by rw [wl];exact i.isLt)
  refine ⟨c,closed_return_packs w wr N wl,fun i pi => pin i.val (by rw [wl];exact i.isLt) ⟨i.isLt,pi⟩⟩

theorem color_marked_cycle {N : Nat} (hN : 3≤N) (P : Fin N → Prop)
    (sep : ∀ {i j k}, i≠j → P i → P j → Walk (cycleGraph N) k i j → 4≤k) :
    ∃ c, Packing (cycleGraph N) c ∧ ∀ i, P i → c i = 1 := by
  by_cases non : ∃ a, P a
  · obtain ⟨a,pa⟩ := non
    let k := a.val+1
    have bound : k≤N := a.isLt
    let Q := fun i : Fin N => P (shift k bound i)
    have eq : shift k bound (⟨N-1,by omega⟩ : Fin N) = a := by
      apply Fin.ext;dsimp [shift,k];split <;> omega
    obtain ⟨c,pc,pin⟩ := cycle_color_at_last hN Q (by simpa [Q,eq]) (by
      intro i j n ne qi qj w
      exact sep (fun e => ne (shift_injective bound i j e)) qi qj (homWalk (shift k bound) (shift_edge bound) w))
    refine ⟨c ∘ shift (N-k) (Nat.sub_le ..),?_,?_⟩
    · apply packing_pullback _ (shift_edge _) pc
      exact fun x y ne e => (ne (shift_injective _ x y e)).elim
    · intro i pi;apply pin
      simpa only [Q,shift_cancel] using pi
  · let a : Fin N := ⟨N-1,by omega⟩
    obtain ⟨c,pc,_⟩ := cycle_color_at_last hN (·=a) rfl (by
      intro i j k ne ia ja _;exact (ne (ia.trans ja.symm)).elim)
    exact ⟨c,pc,fun i p => (non ⟨i,p⟩).elim⟩
#print axioms color_marked_cycle
end FourPacking

