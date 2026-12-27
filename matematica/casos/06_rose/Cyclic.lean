import Spectral
import Mathlib.Data.ZMod.Basic
open scoped BigOperators Polynomial
open Finset Polynomial

namespace BiSpectral
variable {n : ℕ} [NeZero n]
noncomputable def enc (f : ZMod n → ℚ) : ℚ[X] :=
  ∑ i : ZMod n, C (f i)*X^i.val

theorem enc_coeff (f : ZMod n → ℚ) (i : ZMod n) :
    (enc f).coeff i.val = f i := by
  classical
  rw [enc,finset_sum_coeff,Finset.sum_eq_single i]
  · simp [coeff_C_mul_X_pow]
  · intro j _ hji
    rw [coeff_C_mul_X_pow,if_neg (fun h=>hji ((ZMod.val_injective n h).symm))]
  · simp

theorem enc_low (f : ZMod n → ℚ) : (enc f).natDegree<n := by
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  apply lt_of_le_of_lt (b:=n-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le ..).trans (by have:=ZMod.val_lt i;omega)

theorem enc_sum (f g : ZMod n → ℚ) :
    enc (fun i=>f i+g i) = enc f+enc g := by
  simp only [enc,map_add,add_mul,Finset.sum_add_distrib]

theorem wrap (a b : ZMod n) :
    (X^n-1 : ℚ[X]) ∣ X^(a.val+b.val) - X^(a+b).val := by
  by_cases h : a.val+b.val<n
  · rw [ZMod.val_add_of_lt h,sub_self]; exact dvd_zero _
  · rw [ZMod.val_add_val_of_le (Nat.le_of_not_gt h),pow_add]
    exact ⟨X^(a+b).val,by ring⟩

theorem shift_row (f : ZMod n → ℚ) (s : ZMod n) :
    (X^n-1 : ℚ[X]) ∣ X^s.val * enc f - enc (fun i=>f (i-s)) := by
  classical
  have e : enc (fun i=>f (i-s)) = ∑ i:ZMod n, C (f i)*X^(s+i).val := by
    symm;unfold enc
    apply Fintype.sum_equiv (Equiv.addLeft s)
    intro i; change C (f i) * X ^ (s+i).val = C (f (s+i-s)) * X ^ (s+i).val; simp
  rw [e,enc,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  convert dvd_mul_of_dvd_right (wrap s i) (C (f i)) using 1
  ring

noncomputable def stencil (s : List (ZMod n)) : ℚ[X] :=
  (s.map (fun i=> (X : ℚ[X])^i.val)).sum
noncomputable def convolution : List (ZMod n) → (ZMod n → ℚ) → (ZMod n → ℚ)
 | [], _ => fun _=>0
 | s::ss, f => fun i=>f (i-s) + convolution ss f i

theorem graph_row (s : List (ZMod n)) (f : ZMod n → ℚ) :
    (X^n-1 : ℚ[X]) ∣ stencil s * enc f - enc (convolution s f) := by
  induction s with
  | nil => simp [stencil,convolution,enc]
  | cons s ss ih =>
    simp only [stencil,List.map_cons,List.sum_cons,add_mul, convolution] at *
    rw [enc_sum]
    convert dvd_add (shift_row f s) ih using 1
    ring

theorem rows_to_div (a b : List (ZMod n)) (u v : ZMod n → ℚ)
  (row : ∀ i, convolution a u i+convolution b v i=0) :
    (X^n-1 : ℚ[X]) ∣ stencil a*enc u + stencil b*enc v := by
  have e: enc (convolution a u) + enc (convolution b v) = 0 := by
    rw [← enc_sum];simp [enc,row]
  have d:=dvd_add (graph_row a u) (graph_row b v)
  convert d using 1
  linear_combination e

theorem coefficient_collision_impossible (u : ZMod n→ℚ) (hi : Function.Injective u)
    (i j : ZMod n) (hne:i ≠ j) : (enc u).coeff i.val ≠ (enc u).coeff j.val := by
  simpa only [enc_coeff] using (fun h=> hne (hi h) : u i ≠ u j)

theorem graph_determinant {p e : ℕ} [NeZero (p^(e+1))] (hp : p.Prime)
  (a b c d : List (ZMod (p^(e+1)))) (u v : ZMod (p^(e+1))→ℚ) (hu : Function.Injective u)
  (h1 : ∀ i,convolution a u i+convolution b v i=0)
  (h2 : ∀ i,convolution c u i+convolution d v i=0) :
    cyclotomic (p^(e+1)) ℚ ∣ stencil a*stencil d-stencil b*stencil c := by
  have hh : p^e<p^(e+1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos _) hp.one_lt
  have hI : ((p^e:ℕ) : ZMod (p^(e+1))) ≠ 0 := by
    intro h;have h' := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hh,ZMod.val_zero] at h'
    exact (pow_ne_zero _ hp.ne_zero) h'
  apply determinant_from_labels hp _ _ _ _ _ _ (enc_low u) _ (rows_to_div a b u v h1) (rows_to_div c d u v h2)
  simpa only [ZMod.val_natCast_of_lt hh,ZMod.val_zero] using coefficient_collision_impossible u hu _ _ hI

#print axioms graph_row
#print axioms graph_determinant
end BiSpectral
