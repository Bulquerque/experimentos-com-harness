import Transfer
set_option autoImplicit false
namespace M
theorem W_sym (k : Nat) (d : Int) : W k (-d) = W k d := by
 induction k generalizing d with
 | zero => simp [W]
 | succ k ih =>
   simp only [W]
   rw [show -d-1 = -(d+1) by omega, show -d+1 = -(d-1) by omega, ih,ih]
   omega
theorem W_nonneg (k : Nat) (d : Int) : 0 ≤ W k d := by
 induction k generalizing d with
 | zero => simp [W]; split <;> omega
 | succ k ih => simp only [W]; have := ih (d-1); have := ih (d+1); omega
theorem W_par (k : Nat) (d : Int) (h : d%2 ≠ (k:Int)%2) : W k d = 0 := by
 induction k generalizing d with
 | zero => simp only [W]; split <;> omega
 | succ k ih => simp only [W]; rw [ih (d-1) (by omega), ih (d+1) (by omega)]; rfl
theorem W_ratio (k : Nat) (d : Int) :
 ((k:Int)+1+d)*W k (d+1) = ((k:Int)+1-d)*W k (d-1) := by
 induction k generalizing d with
 | zero => simp only [W]; split <;> split <;> omega
 | succ k ih =>
   have h:=ih (d+1)
   have g:=ih (d-1)
   simp only [W,Int.add_sub_cancel,Int.sub_add_cancel] at h g ⊢
   rw [show ((k+1:Nat):Int) = (k:Int)+1 by omega]
   simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.one_mul] at h g ⊢
   omega
theorem even_center_pos (m : Nat) : 0 < W (2*m) 0 := by
 induction m with
 | zero => decide
 | succ m ih =>
   rw [show 2*(m+1) = 2*m+2 by omega]
   change 0 < (W (2*m) (-2) + W (2*m) 0) + (W (2*m) 0 + W (2*m) 2)
   have := W_nonneg (2*m) (-2); have := W_nonneg (2*m) 2; omega
theorem center_pos (m b : Nat) (hb : b<2) : 0 < W (2*m+b) (b:Int) := by
 have e:=even_center_pos m
 have p:=W_nonneg (2*m) 2
 match b with
 | 0 => exact e
 | 1 => change 0 < W (2*m) 0 + W (2*m) 2; omega
 | b+2 => omega

theorem reduced_ratio (m b j : Nat) :
 ((m:Int)+b+j+1)*W (2*m+b) ((b:Int)+2*(j+1)) =
 ((m:Int)-j)*W (2*m+b) ((b:Int)+2*j) := by
 have h:= W_ratio (2*m+b) ((b:Int)+2*j+1)
 rw [show (b:Int)+2*j+1+1=b+2*(j+1) by omega,
     show (b:Int)+2*j+1-1=b+2*j by omega] at h
 have a : ((2*m+b:Nat):Int)+1+(b+2*(j:Int)+1)=((m:Int)+b+j+1)+((m:Int)+b+j+1) := by omega
 have c : ((2*m+b:Nat):Int)+1-(b+2*(j:Int)+1)=((m:Int)-j)+((m:Int)-j) := by omega
 rw [a,c] at h
 simp only [Int.add_mul] at h ⊢; omega
end M
