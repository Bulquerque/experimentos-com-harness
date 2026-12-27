import Structure
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
variable {V : Type}
def NearBranch (G : Simple V) (x : V) := ∃ b, Branch G b ∧ G.adj b x
noncomputable def tag (G : Simple V) (x : V) : Sum V (V → Prop) :=
  if NearBranch G x then .inr (G.adj x) else .inl x
abbrev Image (G : Simple V) := {t : Sum V (V → Prop) // ∃ x, tag G x = t}
noncomputable def π (G : Simple V) (x : V) : Image G := ⟨tag G x,x,rfl⟩
noncomputable def rep {G : Simple V} (q : Image G) : V := Classical.choose q.property
theorem proj_rep {G : Simple V} (q : Image G) : π G (rep q) = q :=
  Subtype.ext (Classical.choose_spec q.property)
theorem tag_twins {G : Simple V} {x y : V} (eq : π G x = π G y) : Twins G x y := by
  intro z
  have E := congrArg Subtype.val eq
  change tag G x = tag G y at E
  unfold tag at E
  split at E <;> split at E <;> simp_all
theorem near_twin_tag {G : Simple V} {x y : V} (hx : NearBranch G x)
    (hy : NearBranch G y) (tw : Twins G x y) : π G x = π G y := by
  apply Subtype.ext
  change tag G x = tag G y
  simp [tag,hx,hy,funext (fun z => propext (tw z))]
noncomputable def quotientGraph (G : Simple V) : Simple (Image G) :=
  ⟨fun x y => G.adj (rep x) (rep y),fun h => G.symm h,fun x => G.loopless (rep x)⟩
theorem quotient_adj {G : Simple V} {x y : V} :
    (quotientGraph G).adj (π G x) (π G y) ↔ G.adj x y := by
  have tx := tag_twins (proj_rep (π G x))
  have ty := tag_twins (proj_rep (π G y))
  constructor
  · intro h
    exact G.symm ((ty x).mp (G.symm ((tx _).mp h)))
  · intro h
    exact (tx _).mpr (G.symm ((ty _).mpr (G.symm h)))
def TwinPairAtBranches (G : Simple V) := ∀ v, Branch G v →
    ∃ x y, G.adj v x ∧ G.adj v y ∧ x ≠ y ∧ Twins G x y
theorem quotient_noBranch {G : Simple V} (deg : Subcubic G) (pairs : TwinPairAtBranches G) :
    ∀ q, ¬ Branch (quotientGraph G) q := by
  intro v H
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩ := H
  have inj : ∀ {p q : Image G}, rep p = rep q → p=q := by
    intro p q e
    rw [← proj_rep p, ← proj_rep q, e]
  have rab : rep a ≠ rep b := fun e => ab (inj e)
  have rac : rep a ≠ rep c := fun e => ac (inj e)
  have rbc : rep b ≠ rep c := fun e => bc (inj e)
  have bv : Branch G (rep v) := ⟨rep a,rep b,rep c,va,vb,vc,rab,rac,rbc⟩
  obtain ⟨x,y,vx,vy,xy,tw⟩ := pairs _ bv
  have E := near_twin_tag (G:=G) ⟨rep v,bv,vx⟩ ⟨rep v,bv,vy⟩ tw
  have allThree := deg (rep v) (rep a) (rep b) (rep c) va vb vc rab rac rbc
  rcases allThree x vx with hx|hx|hx <;> rcases allThree y vy with hy|hy|hy <;>
    subst x <;> subst y <;> simp only [proj_rep] at E <;> simp_all

/-- Uniform structural reduction for every graph satisfying the actual
hypotheses, not an assumption that a path representation was given.
Connected components of this quotient have maximum degree two. -/
theorem reduced_degree_at_most_two (G : Simple V) (deg : Subcubic G)
    (sat : ZeroSat G) (short : ShortAtBranches G) :
    ∀ q, ¬Branch (quotientGraph (trimmed G)) q :=
  quotient_noBranch (trimmed_subcubic deg) (fun _ hv => core_twin_pair deg sat short hv)

#print axioms quotient_adj
#print axioms reduced_degree_at_most_two
end Packing.Graph
