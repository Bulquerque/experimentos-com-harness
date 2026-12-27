import EvenSpokes
open scoped Polynomial BigOperators
open Polynomial
namespace BiSpectral
variable {e : ℕ}
abbrev OneRows (a b : ZZ e) (u v : ZZ e → ℚ) :=
  (∀ i, u (i+half e) + v i + v (i-a) + v (i-b) = 0) ∧
  (∀ i, v (i+half e) + u i + u (i+a) + u (i+b) = 0)

private theorem no_drift (A D : ZZ e → ℚ) (t : ZZ e)
    (periodic : ∀ i,D (i+t)=D i)
    (diff : ∀ i, A (i+t)=A i+D i) : ∀ i, D i=0 := by
  intro i
  have step (k : ℕ) : D (i+k•t)=D i ∧ A (i+k•t)=A i+(k:ℚ)*D i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,←add_assoc,periodic,diff,ih.1,ih.2,Nat.cast_succ]
      exact ⟨rfl,by ring⟩
  have H := (step (N2 e)).2
  have K : N2 e • t=0 := by rw [nsmul_eq_mul];simp
  rw [K,add_zero] at H
  have nz : (N2 e : ℚ)≠0 := by exact_mod_cast (pow_ne_zero (e+1) (by decide : (2:ℕ)≠0))
  rcases mul_eq_zero.mp (show (N2 e:ℚ)*D i=0 by linarith) with h|h
  · exact (nz h).elim
  · exact h

/-- A half-turn pair among the (normalized) three spokes forces equal
labels in opposite layers. This real-space argument also covers n=4. -/
theorem oneInternal_normal {b : ZZ e} {u v : ZZ e→ℚ}
    (row : OneRows (half e) b u v) : ∀ i, u i=v (i-b) := by
  let h := half e
  let A := fun i => u i+u (i+h)
  let B := fun i => v (i-b)+v (i-b+h)
  have hh : h+h=0 := hadd e
  have hn : -h=h := hneg e
  have R (i : ZZ e) : u (i+h)+B (i+b)+v (i-b)=0 := by
    dsimp only [B]; rw [add_sub_cancel_right]
    have E:=row.1 i
    change u (i+h)+v i+v (i-h)+v (i-b)=0 at E
    rw [sub_eq_add_neg i h,hn] at E; linarith
  have S (i : ZZ e) : v (i-b+h)+A (i-b)+u i=0 := by
    have E:=row.2 (i-b)
    simpa only [A,sub_add_cancel,add_assoc] using E
  have R' (i : ZZ e) : u i + B (i+b) + v (i-b+h) = 0 := by
    have E := R (i+h)
    have p : i+h-b=i-b+h := by abel
    have q : B (i+h+b)=B (i+b) := by
      dsimp [B]
      have m : i+h+b-b=i+h := by abel
      rw [m,add_sub_cancel_right,add_assoc,hh,add_zero,add_comm]
    rw [p,q,add_assoc i h h,hh,add_zero] at E;exact E
  have combined (i : ZZ e) : A i+B i+2*A (i-b)=0 ∧ B (i+b)= A (i-b) := by
    have r:=R i;have t:=R' i;have s:=S i
    constructor
    · dsimp [A,B] at *; linarith
    · linarith
  have lag (i : ZZ e) : B i=A (i-b-b) := by
    simpa only [sub_add_cancel] using (combined (i-b)).2
  have mean (i : ZZ e) : A i+2*A (i-b)+A (i-b-b)=0 := by
    have w:=(combined i).1;rw [lag] at w;linarith
  let E := fun i => A (i+(b+b))-A i
  have flipE (i : ZZ e) : E (i+b) = -E i := by
    have r:=mean (i+b+b+b)
    have s:=mean (i+b+b)
    simp only [add_sub_cancel_right] at r s
    dsimp [E]
    simp only [← add_assoc];linarith
  have ez := no_drift A E (b+b) (fun i=>by rw [←add_assoc,flipE,flipE,neg_neg])
      (fun i=>by dsimp [E];ring)
  intro i
  have flat : A i=A (i-b-b) := by
    have z:=ez (i-b-b)
    dsimp [E] at z
    have q : i-b-b+(b+b)=i := by abel
    rw [q] at z;linarith
  have r:=R i; have k:=(combined i).2;rw [k] at r
  have m:=mean i; rw [←flat] at m
  dsimp [A] at m r; linarith

private def steps1 (a b : ZZ e) : List (ZZ e) := [0,0,a,-a,b,-b,a-b,b-a]
private theorem eliminate_one {a b : ZZ e} {u v : ZZ e → ℚ}
    (r : OneRows a b u v) (i : ZZ e) : convolution (steps1 a b) u i=0 := by
  have R:=r.1 (i+half e)
  have S:=r.2 i; have T:=r.2 (i-a);have U:=r.2 (i-b)
  rw [add_assoc i (half e),hadd,add_zero] at R
  have a1 : i+half e-a = i-a+half e := by abel
  have b1 : i+half e-b = i-b+half e := by abel
  rw [a1,b1] at R
  rw [sub_add_cancel] at T U
  have t1 : i-(a-b)=i-a+b := by abel
  have u1 : i-(b-a)=i-b+a := by abel
  simp only [steps1,convolution,sub_zero,sub_neg_eq_add,zero_add,add_zero,t1,u1]
  linarith

private theorem stencil_low {n : ℕ} [NeZero n] (s : List (ZMod n)) :
    (stencil s).natDegree<n := by
  induction s with
  | nil => simp [stencil,Nat.pos_of_ne_zero (NeZero.ne n)]
  | cons a l ih =>
    simpa only [stencil,List.map_cons,List.sum_cons,atom] using
      (lt_of_le_of_lt (natDegree_add_le (atom a) (stencil l)) (max_lt (atom_low a) ih))
private theorem stencil_c {n : ℕ} [NeZero n] (s : List (ZMod n)) (j : ZMod n) :
    (stencil s).coeff j.val = (s.map (fun x=> if x=j then (1:ℚ) else 0)).sum := by
  induction s with
  | nil => simp [stencil]
  | cons a l ih =>
    simp only [stencil,List.map_cons,List.sum_cons,coeff_add] at *
    rw [show (X^a.val : ℚ[X]) = atom a by rfl,atom_coeff,ih]
    by_cases h:a=j <;> simp [SparseDet.hit,h]

theorem oneInternal_antipodal {a b : ZZ e} {u v : ZZ e→ℚ}
    (hu : Function.Injective u) (a0 : a≠0) (b0 : b≠0) (ab : a≠b)
    (row : OneRows a b u v) : a=half e ∨ b=half e ∨ a-b=half e := by
  let T := steps1 a b
  have d := graph_determinant Nat.prime_two T [] [] [0] u (fun _=>0) hu
    (fun i=>by simpa only [convolution,add_zero,T] using eliminate_one row i)
    (fun i=>by simp [convolution])
  have D : cyclotomic (N2 e) ℚ ∣ stencil T := by
    simpa [stencil] using d
  have C := coset_shift Nat.prime_two (stencil_low T) D (0:ZZ e) (half e) (by rw [hval])
  simp only [zero_add,stencil_c] at C
  by_contra! H
  obtain ⟨na,nb,nab⟩ := H
  have negnh {x : ZZ e} (w : x≠half e) : -x≠half e := by
    intro eq; apply w; rw [←neg_neg x,eq,hneg]
  have nba : b-a ≠ half e := by
    simpa only [neg_sub] using negnh nab
  simp [T,steps1,na,nb,nab,nba,negnh na,negnh nb,(hnz e).symm,a0,b0,neg_ne_zero.mpr a0,
    neg_ne_zero.mpr b0,sub_ne_zero.mpr ab,sub_ne_zero.mpr ab.symm] at C
  norm_num at C

theorem oneInternal_impossible {a b : ZZ e} {u v : ZZ e→ℚ} (hu : Function.Injective u)
    (apart : ∀ i j, u i ≠ v j) (a0 : a≠0) (b0 : b≠0) (ab : a≠b)
    (row : OneRows a b u v) : False := by
  rcases oneInternal_antipodal hu a0 b0 ab row with A|B|C
  · subst a;exact apart _ _ (oneInternal_normal row 0)
  · subst b
    have row' : OneRows (half e) a u v := by
      constructor
      · intro i; linarith [row.1 i]
      · intro i; linarith [row.2 i]
    exact apart _ _ (oneInternal_normal row' 0)
  · let w : ZZ e→ℚ := fun i=>v (i-a)
    have cb : b-a=half e := by rw [←neg_sub a b,C,hneg]
    have row' : OneRows (half e) (-a) u w := by
      constructor
      · intro i; dsimp [w]
        have t:i-half e-a=i-b := by rw [←cb]; abel
        rw [t,sub_neg_eq_add,add_sub_cancel_right];linarith [row.1 i]
      · intro i;dsimp [w]
        have t:i+half e-a=i-a+half e := by abel
        have s:i-a+b=i+half e := by rw [←cb];abel
        have p:=row.2 (i-a)
        rw [s,sub_add_cancel] at p
        rw [t];simpa only [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using p
    exact apart _ _ (oneInternal_normal row' 0)
#print axioms oneInternal_normal
#print axioms oneInternal_impossible

end BiSpectral
