import Sign
import Semantics
set_option autoImplicit false
namespace M

-- i is numbered from zero. i+3=n is the third position from the end.
def bestBit (n i : Nat) : Bool := !(decide (i=2 ∨ i+3=n))
theorem coordinate_strict (n i : Nat) (hn : 9≤n) (ho : n%2=1) (hi : i<n) :
 if i=2 ∨ i+3=n then hits n i true < hits n i false else hits n i false < hits n i true := by
 let r := n-1-i
 have hn' : n = r+1+i := by dsimp [r];omega
 have p := sign_all i r 0 (by unfold eligible; omega) (by omega)
 have e : bias i r 0 = hits n i true - hits n i false := by
   rw [←hits_diff,←hn']
 rw [e] at p
 unfold sign at p
 split at p <;> rename_i h
 · rw [if_pos (show i=2 ∨ i+3=n by omega)]; omega
 · rw [if_neg (show ¬(i=2 ∨ i+3=n) by omega)]; omega

theorem coord_optimum (n i : Nat) (b : Bool) (hn : 9≤n) (ho : n%2=1) (hi : i<n) :
 hits n i b ≤ hits n i (bestBit n i) ∧
 (hits n i b = hits n i (bestBit n i) ↔ b = bestBit n i) := by
 have e:=coordinate_strict n i hn ho hi
 by_cases c : i=2 ∨ i+3=n <;> cases b <;>
    simp [c,bestBit] at * <;> omega

def acc : Nat → (Nat→Int) → Int
| 0,_ => 0
| n+1,f => acc n f + f n

theorem acc_mono_eq (n : Nat) (f g : Nat → Int) (h : ∀ i<n,f i ≤ g i) :
 acc n f ≤ acc n g ∧ (acc n f = acc n g ↔ ∀ i<n,f i=g i) := by
 induction n with
 | zero => simp [acc]
 | succ n ih =>
   obtain ⟨bound,iff⟩ := ih (fun i hi=>h i (by omega))
   have last := h n (by omega)
   simp only [acc]
   constructor
   · omega
   · constructor
     · intro z i hi
       have hA : acc n f = acc n g := by omega
       by_cases hl : i=n
       · subst i;omega
       · exact iff.mp hA i (by omega)
     · intro hEq
       have hA := iff.mpr (fun i hi=>hEq i (by omega))
       have hN := hEq n (by omega)
       omega

def best (n : Nat) : Fin n→Bool := fun i => bestBit n i
def total (n : Nat) (g : Fin n→Bool) : Int :=
 acc n (fun i => if h:i<n then hits n i (g ⟨i,h⟩) else 0)

-- Total counts one unit for each correct prediction on each legal key.
theorem one_surplus_unique_optimum (n : Nat) (hn : 9≤n) (ho : n%2=1) (g : Fin n→Bool) :
 total n g ≤ total n (best n) ∧ (total n g = total n (best n) ↔ g = best n) := by
 let f (i : Nat) := if h:i<n then hits n i (g ⟨i,h⟩) else 0
 let h (i : Nat) := if e:i<n then hits n i (best n ⟨i,e⟩) else 0
 have C := acc_mono_eq n f h (by
   intro i hi
   simpa [f,h,hi,best] using (coord_optimum n i (g ⟨i,hi⟩) hn ho hi).1)
 refine ⟨C.1,?_,?_⟩
 · intro eq; funext i
   have e:=C.2.mp eq i i.isLt
   apply (coord_optimum n i (g i) hn ho i.isLt).2.mp
   simpa [f,h,i.isLt,best] using e
 · intro eq; rw [eq]

theorem count_pos (n : Nat) (f : List Bool→Int) (p : ∀ w,0≤f w) : 0≤count n f := by
 induction n generalizing f with
 | zero => simpa [count,words,isum] using p []
 | succ n ih =>
   rw [count_succ]
   exact Int.add_nonneg (ih _ (fun w=>p (true::w))) (ih _ (fun w=>p (false::w)))
theorem positive_normalizer (n : Nat) (hn : 9≤n) (ho : n%2=1) : 0 < count n (wt .e 1) := by
 have c:=coordinate_strict n 0 hn ho (by omega)
 have cg : ¬(0=2 ∨ 0+3=n) := by omega
 rw [if_neg cg] at c
 have f : 0 ≤ hits n 0 false := by
   apply count_pos; intro w; unfold wt; split <;> (try split) <;> omega
 have up : 0 ≤ count n (fun w=>wt .e 1 w - (if w.getD 0 false = true then wt .e 1 w else 0)) := by
   apply count_pos; intro w; unfold wt; split <;> (try split) <;> omega
 rw [count_sub] at up; change 0 ≤ count n (wt .e 1) - hits n 0 true at up
 omega
#print axioms positive_normalizer
#print axioms one_surplus_unique_optimum
end M
