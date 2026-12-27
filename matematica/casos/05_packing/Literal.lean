import Graph
set_option autoImplicit false
namespace ElZeinMortada
open Packing.Graph
/-- Direct four-color finite-carrier interface. A value of Fin 4 is
encoded from zero; the color threshold is its value plus one. -/
def FourColours {V : Type} (G : Simple V) : Prop :=
  ∃ c : V → Fin 4, ∀ u v : V, u≠v → c u = c v →
    ∀ k : Nat, k ≤ (c u).val+1 → ¬ Walk G k u v

theorem packing_iff_four {V : Type} (G : Simple V) :
    (∃ c, Packing G c) ↔ FourColours G := by
  constructor
  · rintro ⟨c,bd,dist⟩
    let f := fun v : V => (⟨c v-1,by have h := bd v;omega⟩ : Fin 4)
    refine ⟨f,?_⟩
    intro u v ne eq k short w
    have h₁ := bd u;have h₂ := bd v
    have ce := congrArg Fin.val eq
    dsimp [f] at ce short
    have cg : c u=c v := by omega
    have gap := dist ne cg w;omega
  · rintro ⟨c,gap⟩
    let f := fun v : V => (c v).val+1
    refine ⟨f,fun v => by have h := (c v).isLt;dsimp [f];omega,?_⟩
    intro u v k ne eq walk
    by_cases ok : f u<k
    · exact ok
    · have ec : c u=c v := Fin.ext (by dsimp [f] at eq;omega)
      exact (gap u v ne ec k (by dsimp [f] at ok;omega) walk).elim

#print axioms packing_iff_four
end ElZeinMortada

