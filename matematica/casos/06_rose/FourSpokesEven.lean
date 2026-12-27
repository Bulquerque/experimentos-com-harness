import Involution
open scoped Polynomial BigOperators
open Polynomial Finset

namespace BiSpectral

theorem stencil_cons {n : Nat} [NeZero n] (a : ZMod n) (S : List (ZMod n)) :
    stencil (a::S) = atom a + stencil S := by simp [stencil,atom]

theorem stencil_low {n : Nat} [NeZero n] (S : List (ZMod n)) :
    (stencil S).natDegree < n := by
  induction S with
  | nil => simp [stencil, Nat.pos_of_ne_zero (NeZero.ne n)]
  | cons a S ih =>
    rw [stencil_cons]; exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (atom_low a) ih)

theorem degree_count {n : Nat} [NeZero n] (S : List (ZMod n)) (j : ZMod n) :
    (stencil S).coeff j.val = (S.count j : ℚ) := by
  induction S with
  | nil => simp [stencil]
  | cons a S ih =>
    rw [stencil_cons,coeff_add,ih,atom_coeff]
    by_cases h:a=j
    · simp [SparseDet.hit,h,List.count_cons, Nat.cast_succ,add_comm]
    · simp [SparseDet.hit,h,List.count_cons, Ne.symm h]

theorem stencil_cyclotomic {p e : Nat} [NeZero (p^(e+1))] (hp : p.Prime)
    (S : List (ZMod (p^(e+1)))) (f : ZMod (p^(e+1)) → ℚ) (hf : Function.Injective f)
    (row : ∀ i, convolution S f i = 0) :
    cyclotomic (p^(e+1)) ℚ ∣ stencil S := by
  letI : Fact p.Prime := ⟨hp⟩
  have hM : cyclotomic (p^(e+1)) ℚ ∣ X^(p^(e+1))-1 :=
    ⟨_,(cyclotomic_prime_pow_mul_X_pow_sub_one ℚ p e).symm⟩
  have h := hM.trans (graph_row S f)
  have z : enc (convolution S f) = 0 := by simp [enc,row]
  rw [z,sub_zero] at h
  have lt : p^e < p^(e+1) := by rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hp.pos _) hp.one_lt
  have a : ((p^e:Nat) : ZMod (p^(e+1))) ≠ 0 := by
    intro e'
    have w := congrArg ZMod.val e'
    rw [ZMod.val_natCast_of_lt lt,ZMod.val_zero] at w
    exact (pow_ne_zero _ hp.ne_zero) w
  apply ((cyclotomic.irreducible_rat (pow_pos hp.pos (e+1))).prime.dvd_mul.mp h).resolve_right
  apply nondivisor_of_separated hp (enc f) (enc_low f)
  simpa only [ZMod.val_natCast_of_lt lt,ZMod.val_zero] using
    coefficient_collision_impossible f hf ((p^e:Nat) : ZMod (p^(e+1))) 0 a

theorem four_rays_half_count {e : Nat} (S : List (ZZ e)) (f : ZZ e → ℚ)
    (hf : Function.Injective f) (row : ∀ i, convolution S f i = 0) :
    ∀ x : ZZ e, S.count (x + half e) = S.count x := by
  intro x
  have h := stencil_cyclotomic Nat.prime_two S f hf row
  have q := coset_shift Nat.prime_two (stencil_low S) h x (half e) (by rw [hval])
  simp only [degree_count] at q
  exact_mod_cast q

theorem four_rays_half_membership {e : Nat} (S : List (ZZ e)) (f : ZZ e → ℚ)
    (hf : Function.Injective f) (row : ∀ i, convolution S f i = 0) :
    ∀ x : ZZ e, x + half e ∈ S ↔ x ∈ S := by
  intro x
  rw [← List.count_pos_iff_mem,← List.count_pos_iff_mem, four_rays_half_count S f hf row]

theorem four_offset_pairs {e : Nat} (S : List (ZZ e)) (f : ZZ e → ℚ)
    (hf : Function.Injective f) (row : ∀ i, convolution S f i = 0)
    (distinct : S.Nodup) (size : S.length = 4) :
    ∃ s t : ZZ e, t ≠ s ∧ t ≠ s+half e ∧
    ∀ x, x∈S ↔ x=s ∨ x=s+half e ∨ x=t ∨ x=t+half e := by
  classical
  let A := S.toFinset
  have cardA : A.card=4 := by change S.toFinset.card=4; rw [List.toFinset_card_of_nodup distinct,size]
  have inv (x : ZZ e) : x + half e ∈ A ↔ x∈A := by
    simpa only [A,List.mem_toFinset] using four_rays_half_membership S f hf row x
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0<A.card)
  have sh : s+half e∈A := (inv s).2 hs
  have sd : s+half e≠s := by simp [hnz]
  have cardB : ((A.erase s).erase (s+half e)).card=2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨sd,sh⟩),Finset.card_erase_of_mem hs,cardA]
  obtain ⟨t,ht'⟩ := Finset.card_pos.mp (by omega : 0<((A.erase s).erase (s+half e)).card)
  have ht := (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).2
  have ts := (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).1
  have tsh := (Finset.mem_erase.mp ht').1
  have th := (inv t).2 ht
  have ht₀ : t+half e≠t := by simp [hnz]
  have ht₁ : t+half e≠s := by
    intro h
    apply tsh
    have h' := congrArg (·+half e) h
    simpa [add_assoc,hadd] using h'
  have ht₂ : t+half e≠s+half e := fun h => ts (add_right_cancel h)
  let B : Finset (ZZ e) := {s,s+half e,t,t+half e}
  have subsetBA : B ⊆ A := by
    intro x hx; simp [B] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have cardB' : B.card=4 := by
    simp [B,Finset.card_insert_of_not_mem,sd.symm,ts.symm,tsh.symm,ht₀.symm,ht₁.symm,ht₂.symm]
  have AB : B=A := Finset.eq_of_subset_of_card_le subsetBA (by rw [cardA,cardB'])
  refine ⟨s,t,ts,tsh,fun x=>?_⟩
  have h : x∈A ↔ x∈B := by rw [AB]
  simpa [A,B] using h

#print axioms four_offset_pairs
end BiSpectral
