import Glue
import CycleArea
import PathArea
import Sharp
import Literal
set_option autoImplicit false
namespace ElZeinMortada
open Packing.Graph
/-- Conjecture 1, §5 of arXiv:2603.25113v1. Finiteness is an
injective numbering of vertices into a finite interval, not a path decomposition. -/
theorem packing_four {V : Type} (G : Simple V) (F : FiniteIndex V)
    (d : Subcubic G) (s : ZeroSat G) (g : ShortAtBranches G) :
    ∃ c : V → Nat, Packing G c := by
  apply glue_original d s g F
  intro z n p _
  by_cases closed : p.Circular
  · exact cycle_local_packing p d s g closed
  · exact path_local_packing p d s g closed

theorem conjecture_1 (N : Nat) (G : Simple (Fin N))
    (d : Subcubic G) (s : ZeroSat G) (g : ShortAtBranches G) : FourColours G :=
  (packing_iff_four G).mp (packing_four G (finite_fin N) d s g)

/-- The upper bound is attained by the six-vertex witness of the earlier
checkpoint. No connectedness or lower bound on the order is needed above. -/
theorem optimality :
    Subcubic FourPacking.six ∧ ZeroSat FourPacking.six ∧ ShortAtBranches FourPacking.six ∧
    FourColours FourPacking.six ∧
    (∀ f : Fin 6 → Nat, Packing FourPacking.six f → ¬(∀ i, f i≤3)) :=
  ⟨FourPacking.six_is_subcubic,FourPacking.six_is_zeroSat,FourPacking.six_local_girth,
   conjecture_1 6 FourPacking.six FourPacking.six_is_subcubic FourPacking.six_is_zeroSat
     FourPacking.six_local_girth,FourPacking.six_requires_four⟩
#print axioms packing_four
#print axioms packing_iff_four
#print axioms conjecture_1
#print axioms optimality
end ElZeinMortada
