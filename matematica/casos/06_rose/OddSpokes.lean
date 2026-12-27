import TwoSpokes
open scoped BigOperators Polynomial
open Polynomial

namespace BiSpectral
variable {p e : ℕ} [NeZero (p^(e+1))]

theorem copied {f : ℚ[X]} (hp : p.Prime) (hdeg:f.natDegree<p^(e+1))
    (hd : cyclotomic (p^(e+1)) ℚ ∣ f) (x y : ZMod (p^(e+1)))
    (heq : x.val%(p^e) = y.val%(p^e)) : f.coeff x.val=f.coeff y.val := by
  have hpos := pow_pos hp.pos e
  have point (i : ZMod (p^(e+1))) : f.coeff i.val = f.coeff (i.val%(p^e)) := by
    have h:=ZMod.val_lt i
    have hd' : i.val/(p^e)<p := (Nat.div_lt_iff_lt_mul hpos).2 (by simpa [pow_succ,Nat.mul_comm] using h)
    have w:=repeated_coeff hp f hdeg hd (Nat.mod_lt i.val hpos) hd'
    rw [Nat.mul_comm (i.val / p ^ e),Nat.mod_add_div] at w
    exact w
  rw [point x, point y,heq]

theorem coset_shift {f : ℚ[X]} (hp : p.Prime) (hdeg:f.natDegree<p^(e+1))
    (hd : cyclotomic (p^(e+1)) ℚ ∣ f) (x s : ZMod (p^(e+1)))
    (hs : p^e ∣ s.val) : f.coeff (x+s).val = f.coeff x.val := by
  apply copied hp hdeg hd
  have hn : p^e ∣ p^(e+1) := ⟨p,pow_succ p e⟩
  rw [ZMod.val_add,Nat.mod_mod_of_dvd _ hn,Nat.add_mod,Nat.mod_eq_zero_of_dvd hs,Nat.add_zero,Nat.mod_mod]

theorem Dspecial {n} [NeZero n] (b c a j : ZMod n) (h : c=b ∨ c= -b) :
    (D b c a).coeff j.val = (SparseDet.detTwo a (-a) (b+b) (-b-b) j : ℤ) := by
  rw [Dcoeff];congr 1
  rcases h with h|h <;> subst c <;> simp [SparseDet.det,SparseDet.detTwo,sub_eq_add_neg] <;> ring

/-- Necessity for every odd prime power, two-spoke presentation,
    directly from the actual sums on both layers. -/
theorem odd_param_necessity (hp : p.Prime) (h3 : 3≤p)
    {a b c : ZMod (p^(e+1))} {u v : ZMod (p^(e+1))→ℚ}
    (hu : Function.Injective u) (ha : a ≠ 0) (he : TwoSpokeEquations b c a u v) :
    (c=b ∨ c= -b) ∧ (a=b+b ∨ a= -(b+b)) := by
  have hbc:=three_blocks hp h3 hu ha he
  refine ⟨hbc,?_⟩
  by_contra! hn
  have hpos := pow_pos hp.pos e
  have h3' := Nat.mul_le_mul_left (p^e) h3
  have hlt1 : p^e < p^(e+1) := by rw [pow_succ]; omega
  have hlt2 : 2*p^e < p^(e+1) := by rw [pow_succ]; omega
  let s : ZMod (p^(e+1)) := (p^e:ℕ)
  let t : ZMod (p^(e+1)) := (2*p^e:ℕ)
  have sv : s.val=p^e := ZMod.val_natCast_of_lt hlt1
  have tv : t.val=2*p^e := ZMod.val_natCast_of_lt hlt2
  have sn : s≠0 := by intro h;have:=congrArg ZMod.val h;rw [sv,ZMod.val_zero] at this;omega
  have tn : t≠0 := by intro h;have:=congrArg ZMod.val h;rw [tv,ZMod.val_zero] at this;omega
  have st : s≠t := by intro h;have:=congrArg ZMod.val h;rw [sv,tv] at this;omega
  have hd:=cyclotomic_dvd_D hp hu he
  have d1:=coset_shift hp (Dlow b c a) hd a s (by rw [sv])
  have d2:=coset_shift hp (Dlow b c a) hd a t (by rw [tv];exact dvd_mul_left _ _)
  simp only [Dspecial _ _ _ _ hbc] at d1 d2
  apply SparseDet.two_mass_obstruction a (-a) (b+b) (-b-b) (a+s) (a+t) hn.1.symm
  · simpa [sub_eq_add_neg] using hn.2.symm
  · exact fun h=>sn (add_left_cancel (show a+s=a+0 by simpa using h.symm))
  · exact fun h=>tn (add_left_cancel (show a+t=a+0 by simpa using h.symm))
  · exact fun h=>st (add_left_cancel h)
  · exact_mod_cast d1
  · exact_mod_cast d2
#print axioms odd_param_necessity
end BiSpectral
