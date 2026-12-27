import Certificate
import Graph
set_option autoImplicit false
namespace FourPacking
def Hist (w : Word) : Word := (w.reverse.take 4).reverse
def Spaced (w : Word) : Prop :=
  (∀ i (hi : i < w.length), 1 ≤ w[i] ∧ w[i] ≤ 4) ∧
    ∀ i j (hi : i < w.length) (hj : j < w.length), i < j → w[i] = w[j] → w[i] < j-i

theorem step_hist (w : Word) (c : Nat) : Hist (Hist w ++ [c]) = Hist (w ++ [c]) := by
  simp [Hist,List.reverse_append,List.take_succ_cons,List.take_take] <;> omega

theorem spaced_snoc (w : Word) (hw : Spaced w) {c : Nat} (lo : 1 ≤ c) (up : c ≤ 4)
    (free : ¬ c ∈ w.reverse.take c) : Spaced (w++[c]) := by
  constructor
  · intro i hi
    by_cases h : i < w.length
    · simpa [List.getElem_append_left _ _ h] using hw.1 i h
    · have : i=w.length := by simp at hi; omega
      subst i; simpa using And.intro lo up
  · intro i j hi hj ij eq
    by_cases h : j < w.length
    · have hh : i < w.length := by omega
      rw [List.getElem_append_left _ _ hh,List.getElem_append_left _ _ h] at eq
      simpa [List.getElem_append_left _ _ hh] using hw.2 i j hh h ij eq
    · have jlast : j=w.length := by simp at hj; omega
      subst j
      have iw : i < w.length := by omega
      rw [List.getElem_append_left _ _ iw] at eq ⊢
      simp at eq
      by_cases out : c < w.length-i
      · omega
      · exfalso; apply free
        let k := w.length-1-i
        have hki : k < w.reverse.length := by simp [k]; omega
        have hkc : k < c := by dsimp [k]; omega
        have eqi : w.length-1-k=i := by dsimp [k]; omega
        apply List.mem_iff_getElem.mpr
        refine ⟨k,by simp; omega,?_⟩
        rw [← List.getElem_take w.reverse hki hkc,List.getElem_reverse hki]
        simpa only [eqi] using eq

theorem run_sound (w p last : Word) (hp : Spaced p) (hr : run (Hist p) w = some last) :
    Spaced (p++w) := by
  induction w generalizing p last with
  | nil => simpa using hp
  | cons c w ih =>
    unfold run at hr
    split at hr
    · rename_i cond
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cond
      obtain ⟨⟨lo,up⟩,free⟩ := cond
      have free' : ¬ c ∈ p.reverse.take c := by
        simpa [Hist,List.take_take,Nat.min_eq_left up] using free
      have S := spaced_snoc p hp lo up free'
      change run (Hist (Hist p ++ [c])) w = _ at hr
      rw [step_hist] at hr
      simpa using ih (p++[c]) last S hr
    · contradiction

/-- Literal application to paths: numbering along the path changes by one per edge. -/
def pathGraph (n : Nat) : Packing.Graph.Simple (Fin n) where
  adj x y := x.val+1 = y.val ∨ y.val+1 = x.val
  symm := fun h => h.symm
  loopless := by intro x h; rcases h with h|h <;> omega

theorem path_walk_lower {n k : Nat} {x y : Fin n} (w : Packing.Graph.Walk (pathGraph n) k x y) :
    x.val ≤ y.val + k ∧ y.val ≤ x.val + k := by
  induction w with
  | nil => omega
  | cons e _ hw => rcases e with e|e <;> omega

theorem path_packing (w : Word) (s : Spaced w) :
    Packing.Graph.Packing (pathGraph w.length) (fun i => w[i.val]) := by
  refine ⟨fun i => s.1 i.val i.isLt,?_⟩
  intro x y n ne hcolor walk
  change w[x.val] = w[y.val] at hcolor
  change w[x.val] < n
  have limits := path_walk_lower walk
  have diff : x.val ≠ y.val := fun eq => ne (Fin.ext eq)
  by_cases h : x.val < y.val
  · have bound := s.2 x.val y.val x.isLt y.isLt h hcolor
    omega
  · have bound := s.2 y.val x.val y.isLt x.isLt (by omega) hcolor.symm
    omega

theorem returns_pack_actual_path (ws : List Word) (ok : ∀ w ∈ ws, w ∈ words) :
    Packing.Graph.Packing (pathGraph (B++ws.join).length)
        (fun i => (B++ws.join)[i.val]) := by
  apply path_packing
  apply run_sound ws.join B B
  · have empty : Spaced [] := by constructor <;> simp
    exact run_sound B [] B empty (by decide)
  · exact returns_compose ws ok
#print axioms returns_pack_actual_path
end FourPacking
