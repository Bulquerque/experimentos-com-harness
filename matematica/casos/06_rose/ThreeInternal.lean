import EvenSpokes
open scoped Polynomial
open Polynomial
namespace BiSpectral.Three
open BiSpectral
variable {e : ℕ}

private theorem perm4 : ∀ b i : ZZ 1, b+b ≠ 0 →
    [i, i + half 1, i-b, i+b].Perm [0,1,2,3] := by decide

private theorem small (b c : ZZ 1) (hb : b+b≠0) (hc : c+c≠0)
    (u v : ZZ 1 → ℚ) (disj : ∀ i j, u i≠v j)
    (r1 : ∀ i, u (i+half 1)+u (i-b)+u (i+b)+v i=0)
    (r2 : ∀ i, v (i+half 1)+v (i-c)+v (i+c)+u i=0) : False := by
  have row (x : ZZ 1) (hx:x+x≠0) (f g: ZZ 1 → ℚ)
      (r : ∀ i, f (i+half 1)+f (i-x)+f (i+x)+g i=0) (i:ZZ 1) :
      f i - g i = f 0 + f 1 + f 2 + f 3 := by
    have h := ((perm4 x i hx).map f).sum_eq
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    linarith [r i]
  exact disj 0 0 (by linarith [row b hb u v r1 0,row b hb u v r1 1, row b hb u v r1 2,row b hb u v r1 3,row c hc v u r2 0])

private noncomputable def charZ (z : ℂ) (x : ZZ e) := z^x.val
private noncomputable def pairZ (z : ℂ) (x : ZZ e) := charZ z x + charZ z (-x)

private theorem char_add {z : ℂ} (hz : IsPrimitiveRoot z (N2 e)) (a b : ZZ e) :
    charZ z (a+b) = charZ z a * charZ z b := by
  unfold charZ; rw [←pow_add]
  by_cases less : a.val+b.val<N2 e
  · rw [ZMod.val_add_of_lt less]
  · rw [ZMod.val_add_val_of_le (Nat.le_of_not_gt less),pow_add,hz.pow_eq_one,mul_one]

private theorem char_half {z : ℂ} (hz : IsPrimitiveRoot z (N2 e)) :
    charZ z (half e) = -1 := by
  have sq := char_add hz (half e) (half e)
  rw [hadd] at sq
  have zero : charZ z (0:ZZ e) = 1 := by simp [charZ]
  rw [zero] at sq
  apply (mul_eq_zero.mp (show (charZ z (half e)-1)*(charZ z (half e)+1)=0 by
    linear_combination -sq)).resolve_left
    (fun h => ?_) |> eq_neg_of_add_eq_zero_left
  have hx : z^(half e).val = z^(0:ZZ e).val := by
    simpa only [charZ,zero] using (sub_eq_zero.mp h).trans zero.symm
  exact hnz e (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hx))

private theorem char_pair_zero {z : ℂ} (hz : IsPrimitiveRoot z (N2 e)) (x : ZZ e)
    (h : pairZ z x = 0) : x+x = half e := by
  have inv := char_add hz x (-x)
  rw [add_neg_cancel] at inv
  have zero : charZ z (0:ZZ e) = 1 := by simp [charZ]
  rw [zero] at inv
  have neg : charZ z (x+x) = charZ z (half e) := by
    rw [char_half hz,char_add hz]
    unfold pairZ at h
    linear_combination (charZ z x)*h+inv
  exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) neg)

private theorem det_eq {b c : ZZ e} {u v : ZZ e→ℚ} (hu:Function.Injective u)
    (r1 : ∀ i, u (i+half e)+u (i-b)+u (i+b)+v i=0)
    (r2 : ∀ i, v (i+half e)+v (i-c)+v (i+c)+u i=0)
    (t : ℂ) (th : t^(2^e) = -1) :
    pairZ t b * pairZ t c - pairZ t b - pairZ t c = 0 := by
  have det := graph_determinant Nat.prime_two [half e,b,-b] [0] [0] [half e,c,-c] u v hu
    (fun i => by simpa [convolution,sub_eq_add_neg,hneg,add_assoc] using r1 i)
    (fun i => by simpa [convolution,sub_eq_add_neg,hneg,add_assoc,add_left_comm,add_comm] using r2 i)
  have zero : aeval t (cyclotomic (2^(e+1)) ℚ) = 0 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ,th]
  obtain ⟨q,eq⟩ := det
  have h := congrArg (fun f : ℚ[X] => aeval t f) eq
  simp only [map_mul,zero,zero_mul,map_sub] at h
  simp [stencil,hval,th] at h
  unfold pairZ charZ
  linear_combination h

private theorem parity_neg (x : ZZ e) : (-x).val % 2 = x.val % 2 := by
  by_cases hx : x=0
  · simp [hx]
  · letI : NeZero x := ⟨hx⟩
    rw [ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt x
    change _ < 2^(e+1) at this
    change (2^(e+1)-_)%2=_
    rw [pow_succ] at this ⊢
    omega

private theorem pair_neg_arg_odd {x : ZZ e} (odd : x.val%2=1) (z:ℂ) :
    pairZ (-z) x = -pairZ z x := by
  have ox : Odd x.val := (Nat.odd_iff).2 odd
  have onx : Odd (-x).val := Nat.odd_iff.mpr (by rwa [parity_neg])
  simp [pairZ,charZ,ox.neg_pow,onx.neg_pow,add_comm]
private theorem pair_neg_arg_even {x : ZZ e} (even : x.val%2=0) (z:ℂ) :
    pairZ (-z) x = pairZ z x := by
  have ox : Even x.val := Nat.even_iff.mpr even
  have onx : Even (-x).val := Nat.even_iff.mpr (by rwa [parity_neg])
  simp [pairZ,charZ,ox.neg_pow,onx.neg_pow]

private theorem double_half_not_odd (k : ℕ) (x : ZZ (k+2)) (h:x+x=half (k+2)) :
    x.val%2=0 := by
  have M : N2 (k+2)=2^k*8 := by simp [N2,pow_add]; ring
  have T : 2^(k+2) =2^k*4 := by simp [pow_add]
  by_cases lt : x.val+x.val<N2 (k+2)
  · have E:=congrArg ZMod.val h
    rw [ZMod.val_add_of_lt lt,hval,T] at E
    omega
  · have E:=ZMod.val_add_val_of_le (a:=x) (b:=x) (Nat.le_of_not_gt lt)
    rw [h,hval,T] at E
    omega

/-- The two layers cannot carry a labeling with distinct values: a primitive
character and its negative impose incompatible equations when one step is odd. -/
theorem no_three_internal {e : ℕ} (hn : 4≤N2 e) (b c : ZZ e)
    (hb : b+b≠0) (hc : c+c≠0) (odd : b.val%2=1 ∨ c.val%2=1)
    (u v : ZZ e→ℚ) (hu:Function.Injective u) (_hv:Function.Injective v)
    (disj: ∀ i j, u i≠v j)
    (r1 : ∀ i, u (i+half e)+u (i-b)+u (i+b)+v i=0)
    (r2 : ∀ i, v (i+half e)+v (i-c)+v (i+c)+u i=0) : False := by
  cases e with
  | zero => contradiction
  | succ s => cases s with
    | zero => exact small b c hb hc u v disj r1 r2
    | succ k =>
      let n := N2 (k+2)
      let z : ℂ := Complex.exp (2*Real.pi*Complex.I / n)
      have hz : IsPrimitiveRoot z (N2 (k+2)) := Complex.isPrimitiveRoot_exp n (by positivity)
      have zh : z^(2^(k+2)) = -1 := by
        simpa [charZ,hval] using char_half hz
      have even : Even (2^(k+2)) := Nat.even_iff.mpr (by simp)
      have nz : (-z)^(2^(k+2)) = -1 := by rw [even.neg_pow,zh]
      have eq := det_eq hu r1 r2 z zh
      have eq' := det_eq hu r1 r2 (-z) nz
      have zeroB (h : b.val%2=1) : pairZ z b≠0 := by
        intro he
        have := double_half_not_odd k b (char_pair_zero hz b he)
        omega
      have zeroC (h : c.val%2=1) : pairZ z c≠0 := by
        intro he
        have := double_half_not_odd k c (char_pair_zero hz c he)
        omega
      by_cases bo : b.val%2=1
      · rw [pair_neg_arg_odd bo] at eq'
        by_cases co : c.val%2=1
        · rw [pair_neg_arg_odd co] at eq'
          have mult : pairZ z b * pairZ z c = 0 := by linear_combination (eq+eq')/2
          exact (mul_eq_zero.mp mult).elim (zeroB bo) (zeroC co)
        · rw [pair_neg_arg_even (show c.val%2=0 by omega)] at eq'
          have c0 : pairZ z c=0 := by linear_combination -(eq+eq')/2
          apply zeroB bo
          rw [c0,mul_zero,zero_sub,sub_zero] at eq
          exact neg_eq_zero.mp eq
      · have co : c.val%2=1 := odd.resolve_left bo
        rw [pair_neg_arg_odd co,pair_neg_arg_even (show b.val%2=0 by omega)] at eq'
        have b0 : pairZ z b=0 := by linear_combination -(eq+eq')/2
        apply zeroC co
        rw [b0,zero_mul,sub_self,zero_sub] at eq
        exact neg_eq_zero.mp eq

#print axioms no_three_internal
end BiSpectral.Three
