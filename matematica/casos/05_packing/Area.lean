import Coordinates
import Restore
set_option autoImplicit false
namespace Packing.Graph
variable {V : Type} {G : Simple V}
def rootOf {G : Simple V} : CapVertex G → Atom G
  | .inl q => q
  | .inr (q,_) => q.val

abbrev Area {n : Nat} (G : Simple V) (p : Line (Axis G) n) :=
  {v : CapVertex G // p.Has (rootOf (G:=G) v)}

def induced {X : Type} (H : Simple X) (P : X → Prop) : Simple {x // P x} :=
  ⟨fun a b => H.adj a.val b.val,fun h => H.symm h,fun x => H.loopless x.val⟩
noncomputable def localDec {n : Nat} (G : Simple V) (p : Line (Axis G) n) : Simple (Area G p) :=
  induced (decorated G) (fun v => p.Has (rootOf (G:=G) v))

theorem root_adj_or_equal {a b : CapVertex G} (e : (decorated G).adj a b) :
    (Axis G).adj (rootOf a) (rootOf b) ∨ rootOf a=rootOf b := by
  cases a <;> cases b
  · exact Or.inl e
  · rename_i v;cases v; exact Or.inr e
  · rename_i u v;cases u;exact Or.inr (Eq.symm e)
  · rename_i u v;cases u;cases v;exact Or.inr (congrArg Subtype.val e.1)
end Packing.Graph
