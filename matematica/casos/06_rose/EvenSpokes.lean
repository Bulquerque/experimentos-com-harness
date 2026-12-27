import Involution
open scoped Polynomial
open Polynomial
namespace BiSpectral

variable {e:ℕ}
private theorem negative_partner {T : Type} [DecidableEq T] (a a' b b' x:T) (ba:b≠a) (b'a:b'≠a)
    (ax:a≠x) (eq:SparseDet.detTwo a a' b b' x = SparseDet.detTwo a a' b b' a) : a'=x := by
  by_contra h
  have h0 : SparseDet.hit a x = 0 := (SparseDet.zero_iff ..).2 ax
  have h1 : SparseDet.hit a' x = 0 := (SparseDet.zero_iff ..).2 h
  have u:=SparseDet.nonnegative b x;have v:=SparseDet.nonnegative b' x;have w:=SparseDet.nonnegative a' a
  unfold SparseDet.detTwo at eq
  rw [h0,h1,(SparseDet.zero_iff ..).2 ba,(SparseDet.zero_iff ..).2 b'a,(SparseDet.one_iff a a).2 rfl] at eq
  omega

theorem even_param_necessity {a b c : ZZ e} {u v : ZZ e→ℚ} (hu:Function.Injective u)
    (hv : Function.Injective v) (ha:a≠0) (he:TwoSpokeEquations b c a u v) :
    (c=b ∨ c= -b) ∧ (a=b+b ∨ a= -(b+b)) := by
  have hd:=cyclotomic_dvd_D Nat.prime_two hu he
  have cp (x:ZZ e) : (D b c a).coeff (x+half e).val = (D b c a).coeff x.val :=
    coset_shift Nat.prime_two (Dlow b c a) hd x _ (by rw [hval])
  have bc : c=b ∨ c= -b := by
    by_contra! ne
    have eq:=cp 0;rw [zero_add] at eq;simp only [Dcoeff] at eq
    have cert:=SparseDet.two_orbit_constraint (0:ZZ e) a (-a) (b+c) (b-c) (-b+c) (-b-c) (half e)
      ha (neg_ne_zero.mpr ha) (hnz e).symm
      (fun h=>ne.2 (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)))
      (sub_ne_zero.mpr ne.1.symm)
      (fun h=>ne.1 (by rw [← neg_neg b];exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)))
      (fun h=>ne.2 (sub_eq_zero.mp h).symm) (by exact_mod_cast eq)
    have rowU (i : ZZ e) : u (i-b)+u (i+b) + (v i+v (i+half e))=0 := by
      simpa only [cert.1,sub_eq_add_neg,hneg,add_assoc] using he.1 i
    have rowV (i : ZZ e) : v (i-c)+v (i+c) + (u i+u (i+half e))=0 := by
      have H:=he.2 i;rw [cert.1] at H;linarith
    exact (same_double_eq_pm b c (vertical_period u v hu b rowU) (vertical_period v u hv c rowV)).elim ne.1 ne.2
  refine ⟨bc,?_⟩
  by_contra! na
  let z:=b+b
  have n1 : z≠a := na.1.symm
  have n2 : -z≠a := na.2.symm
  have n3 : -a ≠ z := by intro h;exact n2 (by rw [← h,neg_neg])
  have nx (x:ZZ e) : x≠x+half e := fun h=>hnz e (add_left_cancel (show x+half e=x+0 by simpa using h.symm))
  have cp2 (x:ZZ e): SparseDet.detTwo a (-a) z (-z) (x+half e)=SparseDet.detTwo a (-a) z (-z) x := by
    have h:=cp x
    simp only [Dspecial _ _ _ _ bc,sub_eq_add_neg] at h
    dsimp only [z]; simp only [neg_add_rev];exact_mod_cast h
  have a1:=negative_partner a (-a) z (-z) (a+half e) n1 n2 (nx a) (cp2 a)
  have z1:=negative_partner z (-z) a (-a) (z+half e) n1.symm n3 (nx z) (by
    have h:=cp2 z;unfold SparseDet.detTwo at *;omega)
  have dbl (x:ZZ e) (h:-x=x+half e) : x+x=half e := by
    calc
      x+x = (-half e) := by linear_combination -h
      _ = _ := hneg e
  exact (same_double_eq_pm z a (dbl z z1) (dbl a a1)).elim na.1 na.2

theorem all_prime_power_param_necessity {p k:ℕ} [NeZero (p^(k+1))] (hp:p.Prime)
    {a b c: ZMod (p^(k+1))} {u v: ZMod (p^(k+1))→ℚ}
    (hu:Function.Injective u) (hv:Function.Injective v) (ha:a≠0)
    (eqs:TwoSpokeEquations b c a u v) : (c=b ∨ c= -b) ∧ (a=b+b ∨ a= -(b+b)) := by
  by_cases h:p=2
  · subst p;exact even_param_necessity hu hv ha eqs
  · exact odd_param_necessity hp (by have:=hp.two_le;omega) hu ha eqs

#print axioms even_param_necessity
#print axioms all_prime_power_param_necessity
end BiSpectral
