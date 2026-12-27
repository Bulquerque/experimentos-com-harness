import Quotient
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : Simple V}
def Mark (G : Simple V) (q : Image G) := ∃ a b, a ≠ b ∧ π G a=q ∧ π G b=q
theorem near_of_collision {a b : V} (hne : a ≠ b) (eq : π G a = π G b) : NearBranch G a := by
  have E := congrArg Subtype.val eq
  change tag G a = tag G b at E
  unfold tag at E
  split at E
  · assumption
  · split at E <;> simp_all
theorem transferEdge {a b : V} {x y : Image G} (ax : π G a=x) (by' : π G b=y)
    (e : (quotientGraph G).adj x y) : G.adj a b := by
  subst x; subst y
  exact quotient_adj.mp e
theorem lift_ne {a b : V} {x y : Image G} (ax : π G a=x) (by' : π G b=y)
    (h : x≠y) : a≠b := by
  intro E
  apply h
  rw [← ax,← by',E]
theorem nonbranch_if_near (sat : ZeroSat G) {a} (near : NearBranch G a) : ¬Branch G a := by
  obtain ⟨p,b,e⟩ := near
  exact sat b e
theorem mark_not_adj (sat : ZeroSat G) {x y : Image G} (X : Mark G x) (Y : Mark G y) :
    ¬(quotientGraph G).adj x y := by
  intro e
  obtain ⟨a,t,at',ax,tx⟩ := X
  obtain ⟨b,u,bu,by',uy⟩ := Y
  have nb := near_of_collision bu (by'.trans uy.symm)
  have nu := near_of_collision (Ne.symm bu) (uy.trans by'.symm)
  have na := near_of_collision at' (ax.trans tx.symm)
  obtain ⟨v,bv,va⟩ := na
  have nonA := sat bv va
  rcases twoNeighbors nonA bu (transferEdge ax by' e) (transferEdge ax uy e) (G.symm va) with h|h
  · exact nonbranch_if_near sat nb (h ▸ bv)
  · exact nonbranch_if_near sat nu (h ▸ bv)

theorem mark_no_common_neighbor (deg : Subcubic G) {x y z : Image G} (ne : x ≠ y)
    (X : Mark G x) (Y : Mark G y) (ezx : (quotientGraph G).adj z x)
    (ezy : (quotientGraph G).adj z y) : False := by
  obtain ⟨a,t,at',ax,tx⟩ := X
  obtain ⟨b,u,bu,by',uy⟩ := Y
  have za := transferEdge (proj_rep z) ax ezx
  have zt := transferEdge (proj_rep z) tx ezx
  have zb := transferEdge (proj_rep z) by' ezy
  have zu := transferEdge (proj_rep z) uy ezy
  rcases deg _ _ _ _ za zt zb at' (lift_ne ax by' ne) (lift_ne tx by' ne) _ zu with h|h|h
  · exact lift_ne ax uy ne h.symm
  · exact lift_ne tx uy ne h.symm
  · exact bu h.symm
theorem branch_next_to_mark {x z w : Image G} (X : Mark G x) (ne : x ≠ w)
    (zx : (quotientGraph G).adj z x) (zw : (quotientGraph G).adj z w) : Branch G (rep z) := by
  obtain ⟨a,t,at',ax,tx⟩ := X
  exact ⟨a,t,rep w,transferEdge (proj_rep z) ax zx,transferEdge (proj_rep z) tx zx,
    zw,at',lift_ne ax (proj_rep w) ne,lift_ne tx (proj_rep w) ne⟩
theorem mark_no_three_edges (sat : ZeroSat G) {x z w y : Image G} (X : Mark G x) (Y : Mark G y)
    (xz : (quotientGraph G).adj x z) (zw : (quotientGraph G).adj z w)
    (wy : (quotientGraph G).adj w y) : False := by
  have ne : x ≠ w := by intro h; subst w; exact mark_not_adj sat X Y wy
  have ne' : y ≠ z := by intro h; subst z; exact mark_not_adj sat X Y xz
  have bz := branch_next_to_mark X ne ((quotientGraph G).symm xz) zw
  have bw := branch_next_to_mark Y ne' wy ((quotientGraph G).symm zw)
  exact sat bz zw bw
/-- Every walk between two distinct multiple fibers has at least four edges.
No coordinate/spine or distance assumptions are used. -/
theorem marked_separation (deg : Subcubic G) (sat : ZeroSat G) {x y : Image G}
    (X : Mark G x) (Y : Mark G y) (ne : x ≠ y) {n}
    (walk : Walk (quotientGraph G) n x y) : 4 ≤ n := by
  cases walk with
  | nil => exact (ne rfl).elim
  | cons a w =>
    cases w with
    | nil => exact (mark_not_adj sat X Y a).elim
    | cons b t =>
      cases t with
      | nil => exact (mark_no_common_neighbor deg ne X Y ((quotientGraph G).symm a) b).elim
      | cons c s =>
        cases s with
        | nil => exact (mark_no_three_edges sat X Y a b c).elim
        | cons => omega
theorem quotient_lift_packing {c : Image G → Nat} (pc : Packing (quotientGraph G) c)
    (marks : ∀ x, Mark G x → c x = 1) : Packing G (c ∘ π G) :=
  packing_pullback (π G) (fun e => quotient_adj.mpr e) pc
    (fun a t ne eq => marks _ ⟨a,t,ne,rfl,eq.symm⟩)
#print axioms marked_separation
#print axioms quotient_lift_packing
end Packing.Graph
