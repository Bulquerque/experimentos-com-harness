import Profile
set_option autoImplicit false
namespace M
def val (x : Int) : P → Int
| [] => 0
| a::p => a + x * val x p
theorem val_plus (x : Int) (p q : P) : val x (plus p q) = val x p + val x q := by
 induction p generalizing q with
 | nil => simp [plus,val]
 | cons a p ih => cases q <;> simp [plus,val,ih,Int.mul_add] <;> omega
theorem val_scale (x c : Int) (p : P) : val x (scale c p) = c*val x p := by
 induction p with
 | nil => simp [scale,val]
 | cons a p ih =>
  change c*a + x*val x (scale c p) = c*(a+x*val x p)
  rw [ih,Int.mul_add]
  exact congrArg (c*a+·) (Int.mul_left_comm _ _ _)
def aff (c : Int) (p : P) := plus (scale c p) (0::p)
theorem val_aff (x c : Int) (p : P) : val x (aff c p) = (x+c)*val x p := by
 simp [aff,val_plus,val_scale,val,Int.add_mul,Int.add_comm]
def rat (b j : Nat) : P → P × P
| [] => ([],[1])
| c::cs =>
 let (n,d) := rat b (j+1) cs
 let e := aff (b+j+1 : Nat) d
 (plus (scale c e) (aff (-(j:Int)) n), e)

theorem rat_den (m b j : Nat) (cs : P) : 0 < val m (rat b j cs).2 := by
 induction cs generalizing j with
 | nil => simp [rat,val]
 | cons c cs ih =>
  simp only [rat,val_aff]
  apply Int.mul_pos (by omega) (ih _)

theorem rat_sound (m b j : Nat) (cs : P) :
 val m (rat b j cs).2 * lin cs (fun i=>wj m b (j+i)) =
 val m (rat b j cs).1 * wj m b j := by
 induction cs generalizing j with
 | nil => simp [rat,lin,val]
 | cons c cs ih =>
   let d := val m (rat b (j+1) cs).2
   let n := val m (rat b (j+1) cs).1
   let t := lin cs (fun i=>wj m b ((j+1)+i))
   let z := wj m b j
   let v := wj m b (j+1)
   let A : Int := (m:Int)+(b+j+1:Nat)
   let B : Int := (m:Int)+(-(j:Int))
   have hyp : d*t = n*v := ih _
   have ratEq : A * v = B * z := by
    simpa [A,B,z,v,wj,Int.sub_eq_add_neg,Int.add_assoc] using reduced_ratio m b j
   have indices : (fun i : Nat=>wj m b (j+(i+1))) = (fun i=>wj m b ((j+1)+i)) := by
    funext i; congr 1; omega
   simp only [rat,val_plus,val_scale,val_aff,lin,Nat.add_zero,indices]
   change (A*d) * (c*z + t) = (c*(A*d) + B*n) * z
   rw [Int.mul_add (A*d) (c*z) t,Int.add_mul (c*(A*d)) (B*n) z]
   have left : A*d*(c*z) = c*(A*d)*z := by ac_rfl
   have right : A*d*t = B*n*z := calc
      A*d*t = A*(d*t) := Int.mul_assoc _ _ _
      _ = A*(n*v) := congrArg (A*·) hyp
      _ = n*(A*v) := by ac_rfl
      _ = n*(B*z) := congrArg (n*·) ratEq
      _ = B*n*z := by ac_rfl
   rw [left,right]

def nonneg : P→Bool | [] => true | a::p => decide (0≤a) && nonneg p
def pos : P→Bool | [] => false | a::p => decide (0<a) && nonneg p
theorem nonneg_eval (m : Nat) (p : P) (h : nonneg p = true) : 0≤val m p := by
 induction p with
 | nil => simp [val]
 | cons a p ih =>
   simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
   exact Int.add_nonneg h.1 (Int.mul_nonneg (by omega) (ih h.2))
theorem pos_eval (m : Nat) (p : P) (h : pos p = true) : 0<val m p := by
 cases p with
 | nil => contradiction
 | cons a p =>
   simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at h
   have h₂:=Int.mul_nonneg (show (0:Int)≤m by omega) (nonneg_eval m p h.2)
   simp only [val]; omega
def eligible (l r : Nat) : Prop := l+r≥8 ∨ l≥5 ∨ r≥5
def sign (l r : Nat) : Int := if l=2 ∨ r=2 then -1 else 1
def cert (l r : Nat) : Bool :=
 let b:=(l+r)%2
 pos (rat b 0 (scale (sign l r) (profile l r b))).1
theorem accepted (m l r : Nat) (h : cert l r = true) :
 0 < sign l r * bias l r (2*m + (l+r)%2) := by
 let b := (l+r)%2
 let cs := scale (sign l r) (profile l r b)
 have hb : b<2 := Nat.mod_lt _ (by decide)
 have p:=pos_eval m _ h
 have z : 0 < wj m b 0 := by simpa [wj] using center_pos m b hb
 have num : 0 < val m (rat b 0 cs).1 := p
 have den := rat_den m b 0 cs
 have id := rat_sound m b 0 cs
 simp only [Nat.zero_add] at id
 have zpos:= Int.mul_pos num z
 rw [←id] at zpos
 change 0 < val m (rat b 0 cs).2 * lin cs (wj m b) at zpos
 have lpos : 0 < lin cs (wj m b) := by
  by_cases hn : 0 < lin cs (wj m b)
  · exact hn
  · have hn' : lin cs (wj m b) ≤ 0 := by omega
    have cy:=Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt den) hn'
    omega
 simpa only [cs,lin_scale,profile_spec l r m b hb,b] using lpos
end M
