import Walk
set_option autoImplicit false
namespace M
abbrev P := List Int
def plus : P → P → P
| [], q => q
| p, [] => p
| a::p,b::q => (a+b)::plus p q
def scale (c : Int) : P → P := List.map (c*·)
def mon : Nat → P | 0 => [1] | n+1 => 0::mon n
def lin : P → (Nat → Int) → Int
| [],_ => 0
| a::p,w => a*w 0 + lin p (fun j => w (j+1))
theorem lin_plus (a b : P) (w : Nat → Int) :
 lin (plus a b) w = lin a w + lin b w := by
 induction a generalizing b w with
 | nil => simp [plus,lin]
 | cons a p ih => cases b <;> simp [plus,lin,ih,Int.add_mul] <;> omega
theorem lin_scale (c : Int) (a : P) (w : Nat → Int) :
 lin (scale c a) w = c * lin a w := by
 induction a generalizing w with
 | nil => simp [scale,lin]
 | cons h t ih =>
   change (c*h)*w 0 + lin (scale c t) (fun j=>w (j+1)) = c*(h*w 0 + lin t (fun j=>w (j+1)))
   rw [ih,Int.mul_add,Int.mul_assoc]
theorem lin_mon (j : Nat) (w : Nat → Int) : lin (mon j) w = w j := by
 induction j generalizing w with
 | zero => simp [mon,lin]
 | succ j ih => simp [mon,lin,ih]

abbrev PV := St → Int → P
def pstep (v : PV) : PV
 | .e, d => plus (v .t (d-1)) (v .f (d+1))
 | .t, d => plus (v .tt (d-1)) (v .f (d+1))
 | .tt,d => v .f (d+1)
 | .f, d => plus (v .t (d-1)) (v .ff (d+1))
 | .ff,d => v .t (d-1)
def pmark (v : PV) : PV
 | .e, d => plus (v .t (d-1)) (scale (-1) (v .f (d+1)))
 | .t, d => plus (v .tt (d-1)) (scale (-1) (v .f (d+1)))
 | .tt,d => scale (-1) (v .f (d+1))
 | .f, d => plus (v .t (d-1)) (scale (-1) (v .ff (d+1)))
 | .ff,d => v .t (d-1)
def pT : Nat → PV → PV
 | 0,x => x
 | n+1,x => pstep (pT n x)
def image (v : PV) (w : Nat→Int) : V := fun s d => lin (v s d) w
theorem image_step (v : PV) (w : Nat→Int) : image (pstep v) w = step (image v w) := by
 funext s d; cases s <;> simp [image,pstep,step,lin_plus]
theorem image_mark (v : PV) (w : Nat→Int) : image (pmark v) w = mark (image v w) := by
 funext s d; cases s <;> simp [image,pmark,mark,lin_plus,lin_scale] <;> omega
theorem image_T (n : Nat) (v : PV) (w : Nat→Int) : image (pT n v) w = T n (image v w) := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [pT,T,image_step,ih]

def wj (m b j : Nat) := W (2*m+b) ((b:Int)+2*j)
def pbase (b : Nat) : PV := fun _ d =>
 if d.natAbs%2=b then mon (d.natAbs/2) else []
theorem image_base (m b : Nat) (h : b<2) : image (pbase b) (wj m b) = finV (2*m+b) := by
 funext s d
 change lin (if d.natAbs%2=b then mon (d.natAbs/2) else []) (wj m b) = W (2*m+b) d
 have hab : ((d.natAbs:Nat):Int)=d ∨ ((d.natAbs:Nat):Int)= -d := by cases d; exact Or.inl rfl; exact Or.inr rfl
 split
 · rename_i he
   rw [lin_mon]; unfold wj
   have e : (b:Int)+2*((d.natAbs/2:Nat):Int) = (d.natAbs:Int) := by omega
   rw [e]; rcases hab with h₁ | h₂
   · rw [h₁]
   · rw [h₂,W_sym]
 · rename_i he
   rw [W_par (2*m+b) d (by omega)]; rfl

def profile (l r b : Nat) := pT l (pmark (pT r (pbase b))) .e 1
theorem profile_spec (l r m b : Nat) (hb : b<2) :
 lin (profile l r b) (wj m b) = bias l r (2*m+b) := by
 change image (pT l (pmark (pT r (pbase b)))) (wj m b) .e 1 = _
 rw [image_T,image_mark,image_T,image_base m b hb]; rfl
end M
