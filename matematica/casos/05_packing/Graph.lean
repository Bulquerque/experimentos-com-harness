import Std
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
structure Simple (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬adj u u

/-- A walk of exactly n edges in a literal undirected graph. -/
inductive Walk {V : Type} (G : Simple V) : Nat → V → V → Prop where
  | nil (u : V) : Walk G 0 u u
  | cons {n u v w} : G.adj u v → Walk G n v w → Walk G (n+1) u w

theorem homWalk {V W : Type} {G : Simple V} {H : Simple W} (f : V → W)
    (hf : ∀ {u v}, G.adj u v → H.adj (f u) (f v)) {n u v}
    (hw : Walk G n u v) : Walk H n (f u) (f v) := by
  induction hw with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (hf e) ih

/-- Color i rules out every walk of length ≤ i between two distinct
vertices of that color. This includes disconnected graphs without assigning
a finite distance between components. -/
def Packing {V : Type} (G : Simple V) (c : V → Nat) : Prop :=
  (∀ v, 1 ≤ c v ∧ c v ≤ 4) ∧
  ∀ {u v n}, u ≠ v → c u = c v → Walk G n u v → c u < n

theorem posLen {V : Type} {G : Simple V} {u v : V} {n : Nat}
    (ne : u ≠ v) (walk : Walk G n u v) : 0 < n := by
  cases walk with
  | nil => exact False.elim (ne rfl)
  | cons => omega

theorem longLen {V : Type} {G : Simple V} {u v : V} {n : Nat}
    (ne : u ≠ v) (nAdj : ¬G.adj u v) (walk : Walk G n u v) : 1 < n := by
  cases walk with
  | nil => exact False.elim (ne rfl)
  | cons e rest =>
    cases rest with
    | nil => exact False.elim (nAdj e)
    | cons => omega

/-- Pull any packing back through an arbitrary graph homomorphism whose
nonsingleton fibers are assigned color 1. Applied simultaneously, this
covers restoring all pairs of independent twins. -/
theorem packing_pullback {V W : Type} {G : Simple V} {H : Simple W} (f : V → W)
    (hf : ∀ {u v}, G.adj u v → H.adj (f u) (f v)) {c : W → Nat}
    (hc : Packing H c) (hc1 : ∀ u v, u ≠ v → f u = f v → c (f u) = 1) :
    Packing G (c ∘ f) := by
  refine ⟨fun v => hc.1 (f v), ?_⟩
  intro u v n une ceq walk
  change c (f u) < n
  by_cases h : f u = f v
  · rw [hc1 u v une h]
    apply longLen une _ walk
    intro e
    have E := hf e
    rw [h] at E
    exact H.loopless _ E
  · exact hc.2 h ceq (homWalk f hf walk)

def remove {V : Type} (G : Simple V) (a : V) : Simple {x : V // x ≠ a} :=
  ⟨fun x y => G.adj x.val y.val, fun h => G.symm h, fun x => G.loopless x.val⟩

noncomputable def twinRet {V : Type} (a t : V) (hne : t ≠ a) (x : V) :
    {x : V // x ≠ a} := by
  exact if h : x=a then ⟨t,hne⟩ else ⟨x,h⟩

/-- Identical (open) neighborhoods. Distinct twins in a simple graph are
automatically nonadjacent, since t is not in its own open neighborhood. -/
def Twins {V : Type} (G : Simple V) (a t : V) := ∀ y, G.adj a y ↔ G.adj t y

theorem twinRet_adj {V : Type} {G : Simple V} {a t : V} (hne : t ≠ a) (tw : Twins G a t)
    {x y} (hxy : G.adj x y) :
    (remove G a).adj (twinRet a t hne x) (twinRet a t hne y) := by
  by_cases hx : x=a <;> by_cases hy : y=a
  · subst x; subst y; exact (G.loopless a hxy).elim
  · subst x; simpa [remove,twinRet,hy] using (tw y).mp hxy
  · subst y; simpa [remove,twinRet,hx] using G.symm ((tw x).mp (G.symm hxy))
  · simpa [remove,twinRet,hx,hy] using hxy

/-- Actual isometry under deletion, stronger than equality of distances:
all walk-length spectra are identical on surviving vertices. -/
theorem twin_delete_walk_iff {V : Type} {G : Simple V} {a t : V} (hne : t ≠ a)
    (tw : Twins G a t) (x y : {v : V // v ≠ a}) (n : Nat) :
    Walk (remove G a) n x y ↔ Walk G n x.val y.val := by
  constructor
  · exact homWalk Subtype.val (fun h => h)
  · intro w
    have h := homWalk (twinRet a t hne) (fun e => twinRet_adj hne tw e) w
    simpa [twinRet,x.property,y.property] using h

/-- One twin can be restored with no assumption on the rest of the graph,
provided its surviving twin has color 1. -/
theorem restore_twin {V : Type} {G : Simple V} {a t : V} (hne : t ≠ a) (tw : Twins G a t)
    {c : {v : V // v ≠ a} → Nat} (hc : Packing (remove G a) c) (one : c ⟨t,hne⟩ = 1) :
    Packing G (c ∘ twinRet a t hne) := by
  refine packing_pullback (twinRet a t hne) (fun h => twinRet_adj hne tw h) hc ?_
  intro u v uv eq
  by_cases hu : u=a
  · simpa [twinRet,hu] using one
  · by_cases hv : v=a
    · rw [eq]; simpa [twinRet,hv] using one
    · exact False.elim (uv (by simpa [twinRet,hu,hv] using congrArg Subtype.val eq))

#print axioms twin_delete_walk_iff
#print axioms restore_twin
#print axioms packing_pullback
end Packing.Graph
