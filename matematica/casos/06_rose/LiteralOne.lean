import Presentation
import OneInternal
open Bicirculants BiSpectral Finset
namespace BiGraph
variable {e:ℕ} {a b: ZZ e}
private abbrev table (a b : ZZ e) := Tab {half e} {half e} {0,a,b}

private theorem oneTabU (i : ZZ e) (a0:a≠0) (b0:b≠0) (ab:a≠b) :
    Neighbors (table a b) (i,false) (i+half e,false) (i,true) (i-a,true) (i-b,true) := by
  constructor
  · simp
  · simp
  · simp
  · intro H; have h:=congrArg Prod.fst H;dsimp at h;apply a0;linear_combination h
  · intro H; have h:=congrArg Prod.fst H;dsimp at h;apply b0;linear_combination h
  · intro H; have h:=congrArg Prod.fst H;dsimp at h;apply ab;linear_combination -h
  · rintro ⟨j,t⟩;cases t
    · simp [table,Tab] 
      constructor
      · intro h;calc j=i+ -(half e) := by linear_combination -h
                    _=i+half e := by rw [hneg]
      · intro h;rw [h];simp [hneg]
    · simp [table,Tab]
      constructor <;> rintro (h|h|h) <;>
        first | (left;linear_combination h;done) | (left;linear_combination -h;done) |
                (right;left;linear_combination h;done) | (right;left;linear_combination -h;done) |
                (right;right;linear_combination h;done) | (right;right;linear_combination -h;done)

private theorem oneTabV (i : ZZ e) (a0:a≠0) (b0:b≠0) (ab:a≠b) :
    Neighbors (table a b) (i,true) (i+half e,true) (i,false) (i+a,false) (i+b,false) := by
  constructor
  · simp
  · simp
  · simp
  · intro H; have h:=congrArg Prod.fst H;dsimp at h;apply a0;linear_combination -h
  · intro H; have h:=congrArg Prod.fst H;dsimp at h;apply b0;linear_combination -h
  · intro H; have h:=congrArg Prod.fst H;dsimp at h;apply ab;linear_combination h
  · rintro ⟨j,t⟩;cases t
    · simp [table,Tab]
      constructor <;> rintro (h|h|h) <;>
        first | (left;linear_combination h;done) | (left;linear_combination -h;done) |
                (right;left;linear_combination h;done) | (right;left;linear_combination -h;done) |
                (right;right;linear_combination h;done) | (right;right;linear_combination -h;done)
    · simp [table,Tab]
      constructor
      · intro h;calc j=i+ -(half e) := by linear_combination -h
                    _=i+half e := by rw [hneg]
      · intro h;rw [h];simp [hneg]

theorem one_table_impossible (a0:a≠0) (b0:b≠0) (ab:a≠b) :
    ¬ DistanceMagic (N2 e) (Tab {half e} {half e} {0,a,b}) := by
  rintro ⟨k,f,law⟩
  let x := fun (t : Bool) (i : ZZ e) => (4:ℚ)*f (i,t)-k
  have eqL (s t:Bool) (i j:ZZ e) (h : x s i=x t j) : (i,s)=(j,t) := by
    dsimp [x] at h
    have E : (f (i,s):ℚ) = f (j,t) := by linarith
    exact law.2.1 _ _ (by exact_mod_cast E)
  apply oneInternal_impossible (u:=x false) (v:=x true) (fun i j h=>congrArg Prod.fst (eqL _ _ _ _ h))
      (fun i j h=>Bool.false_ne_true (congrArg Prod.snd (eqL _ _ i j h))) a0 b0 ab
  constructor
  · intro i
    have H:= sum_neighbors_literal law (oneTabU i a0 b0 ab)
    have E : (f (i+half e,false):ℚ)+f (i,true)+f (i-a,true)+f (i-b,true)=k := by exact_mod_cast H
    dsimp [x];linarith
  · intro i
    have H:= sum_neighbors_literal law (oneTabV i a0 b0 ab)
    have E : (f (i+half e,true):ℚ)+f (i,false)+f (i+a,false)+f (i+b,false)=k := by exact_mod_cast H
    dsimp [x];linarith
#print axioms one_table_impossible
end BiGraph

