import OddSpokes
open scoped Polynomial
open Polynomial
namespace BiSpectral
abbrev N2 (e : ℕ) := 2^(e+1)
abbrev ZZ (e : ℕ) := ZMod (N2 e)
noncomputable def half (e : ℕ) : ZZ e := (2^e : ℕ)
variable {e : ℕ}

theorem h_lt (k : Nat) : 2^k < N2 k := by
  have h := Nat.two_pow_pos k; unfold N2;rw [pow_succ];omega
theorem hval (k : Nat) : (half k).val = 2^k := ZMod.val_natCast_of_lt (h_lt k)
theorem hnz (k : Nat) : half k ≠ 0 := by
  intro h;have h' := congrArg ZMod.val h
  rw [hval,ZMod.val_zero] at h'; exact (Nat.two_pow_pos k).ne' h'
theorem hadd (k : Nat) : half k + half k=0 := by
  unfold half; rw [← Nat.cast_add,show 2^k+2^k=N2 k by unfold N2;rw [pow_succ];omega];simp
theorem hneg (k : Nat) : -(half k) = half k := neg_eq_of_add_eq_zero_right (hadd k)

theorem involution_unique (x : ZZ e) (h:x+x=0) : x=0 ∨ x=half e := by
  by_cases hc : x.val + x.val < N2 e
  · left;apply ZMod.val_injective (N2 e)
    have hx:=congrArg ZMod.val h; rw [ZMod.val_add_of_lt hc,ZMod.val_zero] at hx;rw [ZMod.val_zero];omega
  · right;apply ZMod.val_injective (N2 e)
    have hx:=ZMod.val_add_val_of_le (a:=x) (b:=x) (Nat.le_of_not_gt hc)
    rw [h,ZMod.val_zero,zero_add] at hx;rw [hval];have heq : N2 e = 2^e*2 := pow_succ 2 e;omega

theorem generates_half_aux (k : ℕ) (x : ZZ e) (hn:x≠0) (hz : (2^k : ℕ) • x=0) :
    ∃ t : ℕ, t • x = half e := by
  induction k generalizing x with
  | zero => simp at hz;exact (hn hz).elim
  | succ k ih =>
      by_cases hs:x+x=0
      · exact ⟨1,by simpa using ((involution_unique x hs).resolve_left hn)⟩
      · have hz' : (2^k:ℕ) • (x+x) = 0 := by
          rw [←two_nsmul,←mul_nsmul];simpa [pow_succ,Nat.mul_comm] using hz
        obtain ⟨t,ht⟩:=ih (x+x) hs hz'
        refine ⟨2*t,?_⟩
        rwa [mul_nsmul,two_nsmul]
theorem generates_half (x : ZZ e) (hn:x≠0) : ∃ t : ℕ,t • x=half e := by
  apply generates_half_aux (e+1) x hn
  change N2 e • x =0
  rw [nsmul_eq_mul];simp

theorem period_forbidden (f : ZZ e → ℚ) (h0 : f 0≠0)
    (hopp : ∀i,f (i+half e) = - f i) (x : ZZ e)
    (hp : ∀i,f (i+x)=f i) : x=0 := by
  by_contra hx
  obtain ⟨k,hk⟩:=generates_half x hx
  have ext (t : ℕ) (i : ZZ e) : f (i+t • x)=f i := by
    induction t with
    | zero => simp
    | succ t ih => rw [succ_nsmul,←add_assoc,hp,ih]
  have h:=ext k 0
  rw [hk,hopp] at h;exact h0 (by linarith)

theorem one_antiperiod (f : ZZ e → ℚ) (h0:f 0≠0)
    (hopp : ∀i,f (i+half e) = -f i) (x : ZZ e)
    (hh : ∀i,f (i+x)= -f i) : x=half e := by
  have hperiod (i : ZZ e) : f (i+(x-half e))=f i := by
    rw [sub_eq_add_neg,hneg,←add_assoc,hopp,hh,neg_neg]
  exact sub_eq_zero.mp (period_forbidden f h0 hopp _ hperiod)

theorem vertical_period (u v : ZZ e→ℚ) (hu: Function.Injective u) (b : ZZ e)
    (row : ∀ i, u (i-b)+u (i+b) + (v i+v (i+half e))=0) : b+b=half e := by
  let f : ZZ e → ℚ := fun i=> u i-u (i+half e)
  have hopp (i:ZZ e) : f (i+half e) = -f i := by
    simp [f,add_assoc,hadd]
  have h0 : f 0≠0 := by
    dsimp [f];simp only [zero_add,sub_ne_zero]
    exact fun h => hnz e (hu h).symm
  apply one_antiperiod f h0 hopp
  intro i
  have h1:=row (i+b)
  have h2:=row (i+b+half e)
  rw [add_sub_cancel_right,add_assoc i b b] at h1
  have q1 : i+b+half e-b=i+half e := by abel
  have q2 : i+b+half e+b=i+(b+b)+half e := by abel
  have q3 : i+b+half e+half e=i+b := by rw [add_assoc (i+b),hadd,add_zero]
  rw [q1,q2,q3] at h2
  dsimp [f];linarith

theorem same_double_eq_pm (b c : ZZ e) (hb:b+b=half e) (hc:c+c=half e) : c=b ∨ c= -b := by
  have z:(c-b)+(c-b)=0 := by linear_combination hc-hb
  rcases involution_unique _ z with hv|hv
  · exact Or.inl (sub_eq_zero.mp hv)
  · right
    have h2:(c-b)+half e=0 := by rw [hv,hadd]
    rw [←hb] at h2
    exact eq_neg_of_add_eq_zero_left (show c+b=0 by convert h2 using 1 <;> abel)
#print axioms vertical_period
#print axioms involution_unique
#print axioms same_double_eq_pm
end BiSpectral
