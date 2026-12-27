import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/- General prime-power coefficient periodicity: no analytic Fourier axioms. -/
open scoped BigOperators Polynomial
open Finset Polynomial
namespace BiSpectral

theorem one_block {h p j i t : ℕ} (hj : j<h) (hi : i<p) (ht : t∈range p)
    (q : ℚ[X]) (hq : q.natDegree<h) (hne : t≠i) :
    ((X^h)^t * q).coeff (j+i*h)=0 := by
  rw [← pow_mul,Nat.mul_comm h t,coeff_X_pow_mul']
  split_ifs with ht'
  · apply coeff_eq_zero_of_natDegree_lt
    have hti : t<i := by
      by_contra! e
      have e' : i+1 ≤ t := by omega
      have hh := Nat.mul_le_mul_right h e'
      rw [Nat.succ_mul] at hh
      omega
    have e' := Nat.mul_le_mul_right h (show t+1≤i by omega)
    rw [Nat.succ_mul] at e'
    omega
  · rfl

theorem repeated_coeff {p e : ℕ} (hp : Nat.Prime p) (f : ℚ[X])
    (hf : f.natDegree < p^(e+1))
    (hd : cyclotomic (p^(e+1)) ℚ ∣ f)
    {j i : ℕ} (hj : j<p^e) (hi : i<p) :
    f.coeff (j + i*(p^e)) = f.coeff j := by
  obtain ⟨q,rfl⟩ := hd
  by_cases hq0 : q=0
  · simp [hq0]
  have hp0 := hp.pos
  have hn0 := pow_pos hp0 e
  have hcn : cyclotomic (p ^ (e+1)) ℚ ≠ 0 := cyclotomic_ne_zero _ _
  rw [natDegree_mul hcn hq0,natDegree_cyclotomic,Nat.totient_prime_pow_succ hp,pow_succ] at hf
  have hEq : p^e * (p-1) + p^e = p^e * p := by
    rw [← Nat.mul_succ];congr 1;omega
  have hq : q.natDegree < p^e := by omega
  rw [cyclotomic_prime_pow_eq_geom_sum hp,Finset.sum_mul]
  have calcBlock (k : ℕ) (hk : k<p) :
      (∑ t ∈ range p, (X ^ p ^ e)^t * q).coeff (j+k*p^e) = q.coeff j := by
    rw [finset_sum_coeff, Finset.sum_eq_single k]
    · rw [← pow_mul,Nat.mul_comm (p^e) k,coeff_X_pow_mul]
    · intro t ht hne
      exact one_block hj hk ht q hq hne
    · simp [hk]
  have z := calcBlock 0 hp0
  simpa using (calcBlock i hi).trans z.symm

theorem nondivisor_of_separated {p e : ℕ} (hp : Nat.Prime p) (f : ℚ[X])
    (hf : f.natDegree < p^(e+1)) (hsep : f.coeff (p^e) ≠ f.coeff 0) :
    ¬ (cyclotomic (p^(e+1)) ℚ ∣ f) := by
  intro hd
  apply hsep
  simpa using repeated_coeff hp f hf hd (j:=0) (i:=1) (pow_pos hp.pos _) hp.one_lt

theorem determinant_from_labels {p e : ℕ} (hp : Nat.Prime p) (A B C E U V : ℚ[X])
    (hu : U.natDegree<p^(e+1)) (hsep : U.coeff (p^e) ≠ U.coeff 0)
    (row1 : X^(p^(e+1)) - 1 ∣ A*U+B*V)
    (row2 : X^(p^(e+1)) - 1 ∣ C*U+E*V) :
    cyclotomic (p^(e+1)) ℚ ∣ (A*E-B*C) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hM : cyclotomic (p^(e+1)) ℚ ∣ X^(p^(e+1))-1 :=
    ⟨_,(cyclotomic_prime_pow_mul_X_pow_sub_one ℚ p e).symm⟩
  have hD := dvd_sub (dvd_mul_of_dvd_right (hM.trans row1) E)
                     (dvd_mul_of_dvd_right (hM.trans row2) B)
  have he : E*(A*U+B*V)-B*(C*U+E*V) = (A*E-B*C)*U := by ring
  rw [he] at hD
  apply ((cyclotomic.irreducible_rat (pow_pos hp.pos (e+1))).prime.dvd_mul.mp hD).resolve_right
  exact nondivisor_of_separated hp U hu hsep

#print axioms repeated_coeff
#print axioms nondivisor_of_separated
#print axioms determinant_from_labels
end BiSpectral
