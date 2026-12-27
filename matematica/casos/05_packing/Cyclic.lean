import Semantic
set_option autoImplicit false
namespace FourPacking
def cycleGraph (n : Nat) : Packing.Graph.Simple (Fin n) where
  adj x y := x ≠ y ∧ (x.val+1=y.val ∨ y.val+1=x.val ∨
    (x.val+1=n ∧ y.val=0) ∨ (y.val+1=n ∧ x.val=0))
  symm := by
    intro x y e
    obtain ⟨ne,h⟩ := e
    refine ⟨Ne.symm ne,?_⟩
    rcases h with h|h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  loopless := fun _ e => e.1 rfl
def arc (n i j : Nat) : Nat :=
  if i<j then min (j-i) (n+i-j) else min (i-j) (n+j-i)
theorem arc_self (n i : Nat) : arc n i i = 0 := by simp [arc]
theorem arc_symm (n i j : Nat) : arc n i j = arc n j i := by
  unfold arc; split <;> split <;> omega
theorem arc_lip {n : Nat} {x y z : Fin n} (e : (cycleGraph n).adj x y) :
    arc n x.val z.val ≤ arc n y.val z.val + 1 := by
  obtain ⟨_,h⟩ := e
  have := x.isLt; have := y.isLt; have := z.isLt
  unfold arc
  rcases h with h|h|⟨h1,h2⟩|⟨h1,h2⟩ <;> split <;> split <;> omega
theorem arc_le_walk {n k : Nat} {x y : Fin n} (walk : Packing.Graph.Walk (cycleGraph n) k x y) :
    arc n x.val y.val ≤ k := by
  induction walk with
  | nil => simp [arc_self]
  | @cons k x y z e _w ih =>
    have lip := arc_lip (z:=z) e
    exact Nat.le_trans lip (Nat.succ_le_succ ih)

theorem spaced_suffix {a b : Word} (S : Spaced (a++b)) : Spaced b := by
  have get : ∀ i (hi : i < b.length), (a++b)[a.length+i]'(by simp <;> omega) = b[i] := by
    intro i hi
    rw [List.getElem_append_right _ _ (by omega)]
    all_goals first | omega | exact hi | congr 1 <;> omega
  constructor
  · intro i hi
    have h := S.1 (a.length+i) (by simp <;> omega)
    simpa only [get i hi] using h
  · intro i j hi hj ij eq
    have p := S.2 (a.length+i) (a.length+j) (by simp <;> omega) (by simp <;> omega) (by omega)
      (by rw [get i hi,get j hj];exact eq)
    rw [get i hi] at p
    omega

theorem repeated_word_packs_cycle (w : Word) (S : Spaced (w++w)) :
    Packing.Graph.Packing (cycleGraph w.length) (fun i => w[i.val]) := by
  have bound (i j : Fin w.length) (ij : i.val < j.val) (eq : w[i.val] = w[j.val]) :
      w[i.val] < arc w.length i.val j.val := by
    have a := S.2 i.val j.val (by simp <;> omega) (by simp <;> omega) ij
      (by simpa only [List.getElem_append_left _ _ i.isLt,List.getElem_append_left _ _ j.isLt] using eq)
    rw [List.getElem_append_left _ _ i.isLt] at a
    have hi := i.isLt; have _hj := j.isLt
    have get : (w++w)[w.length+i.val]'(by simp <;> omega) = w[i.val] := by
      rw [List.getElem_append_right _ _ (by omega)]
      all_goals first | omega | exact hi | congr 1 <;> omega
    have b := S.2 j.val (w.length+i.val) (by simp <;> omega) (by simp <;> omega) (by omega)
      (by rw [List.getElem_append_left _ _ j.isLt,get];exact eq.symm)
    rw [List.getElem_append_left _ _ j.isLt,←eq] at b
    simp [arc,ij];omega
  refine ⟨fun i => (spaced_suffix S).1 i.val i.isLt,?_⟩
  intro x y n ne eq walk
  change w[x.val] = w[y.val] at eq
  change w[x.val] < n
  have diff : x.val ≠ y.val := fun e => ne (Fin.ext e)
  have aw := arc_le_walk walk
  by_cases h : x.val < y.val
  · exact Nat.lt_of_lt_of_le (bound x y h eq) aw
  · rw [arc_symm] at aw
    rw [eq]
    exact Nat.lt_of_lt_of_le (bound y x (by omega) eq.symm) aw

theorem returns_pack_actual_cycle (ws : List Word) (ok : ∀ w ∈ ws, w ∈ words) :
    Packing.Graph.Packing (cycleGraph ws.join.length) (fun i => ws.join[i.val]) := by
  apply repeated_word_packs_cycle
  apply spaced_suffix (a:=B)
  have empty : Spaced [] := by constructor <;> simp
  have state : Spaced B := run_sound B [] B empty (by decide)
  apply run_sound _ _ B state
  rw [run_append]
  change (run B ws.join).bind _ = _
  rw [returns_compose ws ok]
  exact returns_compose ws ok
#print axioms returns_pack_actual_cycle
end FourPacking
