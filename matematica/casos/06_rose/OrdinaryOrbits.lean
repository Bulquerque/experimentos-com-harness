import OrbitPresentation
set_option autoImplicit false
open Bicirculants Function
namespace BiGraph
/-- One graph automorphism, two disjoint and exhaustive ordinary orbits, each
with least positive period n. This definition does not use coordinates,
spoke offsets, a Fourier hypothesis, or a labeling. -/
def TwoEqualOrbits {X : Type} (g : Adj X) (n : ℕ) : Prop :=
  ∃ (σ : Equiv.Perm X) (u v : X),
    (∀ x y, g x y ↔ g (σ x) (σ y)) ∧
    minimalPeriod (σ : X → X) u = n ∧ minimalPeriod (σ : X → X) v = n ∧
    (∀ k l : ℕ, (σ : X → X)^[k] u ≠ (σ : X → X)^[l] v) ∧
    ∀ x : X, (∃ k : ℕ, (σ : X → X)^[k] u=x) ∨ (∃ k : ℕ, (σ : X → X)^[k] v=x)

theorem two_cycle_chart {X:Type} {g:Adj X} {n:ℕ} [NeZero n]
    (cycles: TwoEqualOrbits g n) : OrbitChart g n := by
  classical
  obtain ⟨σ,u,v,edge,pu,pv,dis,cover⟩:=cycles
  let s : X → X := σ
  let base : Bool → X := fun t => if t then v else u
  have per (t : Bool) : minimalPeriod s (base t) = n := by cases t <;> first | exact pu | exact pv
  let F : P n → X := fun x => s^[x.1.val] (base x.2)
  have inj : Injective F := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases same : a=b
    · subst b
      have H : i.val=j.val :=
        (iterate_eq_iterate_iff_of_lt_minimalPeriod (f:=s) (x:=base a)
          (by rw [per]; exact ZMod.val_lt i) (by rw [per];exact ZMod.val_lt j)).mp h
      exact Prod.ext (ZMod.val_injective n H) rfl
    · cases a <;> cases b <;> first | contradiction | exact (dis i.val j.val h).elim | exact (dis j.val i.val h.symm).elim
  have eqmod (k : ℕ) (t : Bool) : F ((k:ZMod n),t)=s^[k] (base t) := by
    have h := iterate_mod_minimalPeriod_eq (f:=s) (x:=base t) (n:=k)
    simpa [F,ZMod.val_natCast,per] using h
  have onto : Surjective F := by
    intro x
    rcases cover x with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨((k:ZMod n),false),(eqmod k false).trans h⟩
    · exact ⟨((k:ZMod n),true),(eqmod k true).trans h⟩
  let e : P n ≃ X := Equiv.ofBijective F ⟨inj,onto⟩
  have succ (i : ZMod n) (t : Bool) : F (i+1,t)=s (F (i,t)) := by
    have cast : ((i.val+1:ℕ):ZMod n)=i+1 := by simp
    have h := eqmod (i.val+1) t
    rw [cast,iterate_succ_apply'] at h
    exact h
  refine ⟨e,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  change g (F (i,a)) (F (j,b)) ↔ g (F (i+1,a)) (F (j+1,b))
  rw [succ,succ];exact edge _ _

#print axioms two_cycle_chart
end BiGraph
