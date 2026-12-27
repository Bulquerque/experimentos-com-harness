import Tiles
import Marks
set_option autoImplicit false
namespace FourPacking
open Packing.Graph
/-- Walk-preserving injective maps preserve any packing by restriction. -/
theorem restrict_packing {V W : Type} {G : Simple V} {H : Simple W} (ι : V → W)
    (inj : ∀ {x y}, ι x = ι y → x=y) (hom : ∀ {u v}, G.adj u v → H.adj (ι u) (ι v))
    {f : W → Nat} (p : Packing H f) : Packing G (f ∘ ι) :=
  packing_pullback ι hom p (fun _ _ ne eq => (ne (inj eq)).elim)

theorem fin5_cases : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
instance (n : Nat) (a b : Fin n) : Decidable ((cycleGraph n).adj a b) := by unfold cycleGraph; infer_instance
-- Finite pigeonhole obstruction expressed solely as equal-color distance tests.
def bad5 (a b c d e : Fin 3) : Bool :=
  let x : List (Fin 3) := [a,b,c,d,e]
  (List.range 5).any (fun i => (List.range 5).any (fun j =>
    i < j && x[i]! == x[j]! && arc 5 i j ≤ x[i]!.val+1))
theorem pentagon_obstruction : ∀ a b c d e : Fin 3, bad5 a b c d e = true := by decide
-- Every pair in C5 has a witness of a shortest path of length at most 2.
theorem walk_arc5 (x y : Fin 5) : Walk (cycleGraph 5) (arc 5 x.val y.val) x y := by
  have ix := fin5_cases x
  have iy := fin5_cases y
  rcases ix with e|e|e|e|e <;> subst x <;> rcases iy with e|e|e|e|e <;> subst y <;>
    first | exact .nil _
          | exact .cons (by decide) (.nil _)
          | exact .cons (v:=0) (by decide) (.cons (by decide) (.nil _))
          | exact .cons (v:=1) (by decide) (.cons (by decide) (.nil _))
          | exact .cons (v:=2) (by decide) (.cons (by decide) (.nil _))
          | exact .cons (v:=3) (by decide) (.cons (by decide) (.nil _))
          | exact .cons (v:=4) (by decide) (.cons (by decide) (.nil _))

theorem pentagon_not_three (f : Fin 5 → Nat) (p : Packing (cycleGraph 5) f) : ¬(∀ i, f i ≤ 3) := by
  intro ub
  let g (i : Fin 5) : Fin 3 := ⟨f i-1,by have lo:= (p.1 i).1; have hi := ub i; omega⟩
  have val (i : Fin 5) : (g i).val+1=f i := by simp [g]; have := (p.1 i).1; omega
  have h := pentagon_obstruction (g 0) (g 1) (g 2) (g 3) (g 4)
  let cs := [g 0,g 1,g 2,g 3,g 4]
  have get (i : Fin 5) : cs[i.val]! = g i := by
    rcases fin5_cases i with e|e|e|e|e <;> subst i <;> rfl
  change (List.range 5).any (fun i => (List.range 5).any (fun j =>
    i<j && cs[i]! == cs[j]! && arc 5 i j ≤ cs[i]!.val+1))=true at h
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨i,hi,j,hj,⟨ij,eq⟩,le⟩ := h
  let x : Fin 5 := ⟨i,hi⟩
  let y : Fin 5 := ⟨j,hj⟩
  change cs[x.val]! = cs[y.val]! at eq
  rw [get,get] at eq
  have same : f x=f y := by rw [←val x,←val y,eq]
  have ne : x≠y := fun e => (Nat.ne_of_lt ij) (congrArg Fin.val e)
  have lt := p.2 ne same (walk_arc5 x y)
  change arc 5 x.val y.val ≤ cs[x.val]!.val+1 at le
  rw [get,val] at le;omega

/-- The circle of four distinct colors really is tight within the marked
square-cycle family: a five-cycle with a clone at one site. -/
theorem sharp_square_cycle : (∃ f, Packing (squareCycle [5]) f) ∧
    ∀ f, Packing (squareCycle [5]) f → ¬(∀ x, f x ≤ 3) := by
  refine ⟨marked_square_cycles_four_colorable [5] (by simp),?_⟩
  intro f P ub
  let ι (i : Fin 5) : Vertex [5] := ⟨(i,false),by simp⟩
  have inj {x y} (eq : ι x=ι y) : x=y := congrArg (fun p : Vertex [5] => p.val.1) eq
  have p : Packing (cycleGraph 5) (f ∘ ι) := restrict_packing ι inj (fun h => h) P
  exact pentagon_not_three (f ∘ ι) p (fun i => ub (ι i))
/-- Six-vertex witness to optimality inside the literal local-girth class.
Vertices 0..4 span the pentagon; vertex 5 duplicates vertex 4. -/
def proj6 (u : Fin 6) : Fin 5 := ⟨min u.val 4,by omega⟩
def six : Simple (Fin 6) :=
  ⟨fun u v => (cycleGraph 5).adj (proj6 u) (proj6 v),fun h => (cycleGraph 5).symm h,
   fun u => (cycleGraph 5).loopless (proj6 u)⟩
instance (a b : Fin 6) : Decidable (six.adj a b) := by unfold six;infer_instance
def triBad (v a b c : Fin 6) : Prop := six.adj v a ∧ six.adj v b ∧ six.adj v c ∧ a≠b ∧ a≠c ∧ b≠c
instance (v a b c : Fin 6) : Decidable (triBad v a b c) := by unfold triBad;infer_instance
instance (a : Fin 6) : Decidable (Branch six a) := by
  by_cases h : ∀ x y z : Fin 6, ¬ triBad a x y z
  · exact isFalse (by intro ⟨x,y,z,H⟩;exact h x y z H)
  · exact isTrue (Classical.byContradiction (fun H => h (fun x y z hx => H ⟨x,y,z,hx⟩)))
theorem six_is_subcubic : Subcubic six := by unfold Subcubic; decide
theorem six_is_zeroSat : ZeroSat six := by unfold ZeroSat; decide
theorem six_local_girth : ShortAtBranches six := by
  intro v hv
  have h : ∀ u : Fin 6, Branch six u → u=0 ∨ u=3 := by decide
  rcases h v hv with e|e <;> subst v <;> right
  · exact ⟨4,3,5,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨4,0,5,by decide,by decide,by decide,by decide,by decide,by decide⟩
def embed5 (i : Fin 5) : Fin 6 := ⟨i.val,by have := i.isLt;omega⟩
theorem six_requires_four (f : Fin 6 → Nat) (h : Packing six f) : ¬ (∀ i, f i ≤ 3) := by
  have inverse (i : Fin 5) : proj6 (embed5 i) = i := by apply Fin.ext; change min i.val 4 = i.val; apply Nat.min_eq_left;have := i.isLt;omega
  have inj {u v : Fin 5} (he : embed5 u = embed5 v) : u = v := by
    rw [←inverse u,←inverse v,he]
  have hom {u v : Fin 5} (e : (cycleGraph 5).adj u v) : six.adj (embed5 u) (embed5 v) := by
    change (cycleGraph 5).adj (proj6 (embed5 u)) (proj6 (embed5 v))
    rwa [inverse,inverse]
  intro ub
  exact pentagon_not_three _ (restrict_packing embed5 inj (fun e => hom e) h) (fun x => ub _)
#print axioms six_is_subcubic
#print axioms six_is_zeroSat
#print axioms six_local_girth
#print axioms six_requires_four
#print axioms sharp_square_cycle
end FourPacking
