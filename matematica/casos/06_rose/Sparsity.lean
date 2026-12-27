import Std

/- Necessary register from the read-off of the determinant's coefficients.
   Library-free; this does not assume a conclusion about colorability. -/
set_option autoImplicit false
namespace SparseDet
def hit {A : Type} [DecidableEq A] (x j : A) : Int := if x=j then 1 else 0
theorem nonnegative {A : Type} [DecidableEq A] (x j : A) : 0≤hit x j := by unfold hit;split <;> decide
theorem unitBound {A : Type} [DecidableEq A] (x j : A) : hit x j≤1 := by unfold hit;split <;> decide
theorem one_iff {A : Type} [DecidableEq A] (x j : A) : hit x j=1 ↔ x=j := by
  by_cases h:x=j <;> simp [hit,h]
theorem zero_iff {A : Type} [DecidableEq A] (x j : A) : hit x j=0 ↔ x≠j := by
  by_cases h:x=j <;> simp [hit,h]

def det {A : Type} [DecidableEq A] (zero a ma b1 b2 b3 b4 j : A) : Int :=
  hit b1 j + hit b2 j + hit b3 j + hit b4 j - 2*(hit zero j) - hit a j - hit ma j

/- Called with j=h, k=2h, and determinant periodic in step h. -/
theorem four_mass_obstruction {A : Type} [DecidableEq A] (o a a' b1 b2 b3 b4 j k : A)
  (ho: a≠o) (ho' : a'≠o) (hj:o≠j) (hk:o≠k) (hjk:j≠k)
  (h1:b1≠o) (h2:b2≠o) (h3:b3≠o) (h4:b4≠o)
  (e1:det o a a' b1 b2 b3 b4 j=det o a a' b1 b2 b3 b4 o)
  (e2:det o a a' b1 b2 b3 b4 k=det o a a' b1 b2 b3 b4 o) : False := by
  have z : det o a a' b1 b2 b3 b4 o = -2 := by simp [det,hit,h1,h2,h3,h4,ho,ho']
  have collision (x : A) (hx:o≠x) (e : det o a a' b1 b2 b3 b4 x = -2) : a=x := by
    apply Classical.byContradiction;intro ne
    have h0 : hit o x=0 := (zero_iff ..).2 hx
    have hA : hit a x=0 := (zero_iff ..).2 ne
    have s1:= nonnegative b1 x; have s2:=nonnegative b2 x
    have s3:= nonnegative b3 x; have s4:=nonnegative b4 x; have s5:=unitBound a' x
    unfold det at e; omega
  exact hjk ((collision j hj (e1.trans z)).symm.trans (collision k hk (e2.trans z)))

theorem two_orbit_constraint {A : Type} [DecidableEq A] (o a a' b1 b2 b3 b4 j : A)
  (ho:a≠o) (ho':a'≠o) (hj:o≠j)
  (h1:b1≠o) (h2:b2≠o) (h3:b3≠o) (h4:b4≠o)
  (e:det o a a' b1 b2 b3 b4 j=det o a a' b1 b2 b3 b4 o) : a=j ∧ a'=j := by
  have z: det o a a' b1 b2 b3 b4 o = -2 := by simp [det,hit,h1,h2,h3,h4,ho,ho']
  have e' := e.trans z
  have s0 : hit o j=0 := (zero_iff ..).2 hj
  have s1:=nonnegative b1 j; have s2:=nonnegative b2 j
  have s3:=nonnegative b3 j; have s4:=nonnegative b4 j
  have s5:=unitBound a j; have s6:=unitBound a' j
  unfold det at e'
  exact ⟨(one_iff ..).1 (by omega),(one_iff ..).1 (by omega)⟩

def detTwo {A : Type} [DecidableEq A] (a a' b b' j : A) : Int :=
  hit b j+hit b' j-hit a j-hit a' j
theorem two_mass_obstruction {A : Type} [DecidableEq A] (a a' b b' j k : A)
    (h1:b≠a) (h2:b'≠a) (hj:a≠j) (hk:a≠k) (hjk:j≠k)
    (e1:detTwo a a' b b' j=detTwo a a' b b' a)
    (e2:detTwo a a' b b' k=detTwo a a' b b' a) : False := by
  have z : detTwo a a' b b' a < 0 := by
    have h:=nonnegative a' a
    unfold detTwo; rw [(zero_iff ..).2 h1,(zero_iff ..).2 h2,(one_iff a a).2 rfl];omega
  have fall (x : A) (hax:a≠x) (e:detTwo a a' b b' x=detTwo a a' b b' a) : a'=x := by
    apply Classical.byContradiction;intro ne
    have h : detTwo a a' b b' x < 0 := by rw [e];exact z
    have u:=nonnegative b x; have v:=nonnegative b' x
    unfold detTwo at h;rw [(zero_iff ..).2 hax,(zero_iff ..).2 ne] at h;omega
  exact hjk ((fall j hj e1).symm.trans (fall k hk e2))
#print axioms four_mass_obstruction
#print axioms two_orbit_constraint
#print axioms two_mass_obstruction
end SparseDet
