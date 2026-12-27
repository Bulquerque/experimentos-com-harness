import Lean
set_option autoImplicit false
namespace M
inductive St | e | t | tt | f | ff deriving DecidableEq, Repr
abbrev V := St → Int → Int
def step (v : V) : V
 | .e, d => v .t (d-1) + v .f (d+1)
 | .t, d => v .tt (d-1) + v .f (d+1)
 | .tt,d => v .f (d+1)
 | .f, d => v .t (d-1) + v .ff (d+1)
 | .ff,d => v .t (d-1)
def mark (v : V) : V
 | .e, d => v .t (d-1) - v .f (d+1)
 | .t, d => v .tt (d-1) - v .f (d+1)
 | .tt,d => - v .f (d+1)
 | .f, d => v .t (d-1) - v .ff (d+1)
 | .ff,d => v .t (d-1)
def U (v : V) : V := fun s d => v s (d-1) + v s (d+1)
def tri (a b c : V) : V := fun s d => a s d + b s d + c s d
def T : Nat → V → V
 | 0,x => x
 | n+1,x => step (T n x)
def W : Nat → Int → Int
 | 0,d => if d = 0 then 1 else 0
 | k+1,d => W k (d-1) + W k (d+1)
def finV (k : Nat) : V := fun _ d => W k d
def bias (l r k : Nat) : Int := T l (mark (T r (finV k))) .e 1

theorem step_tri (a b c : V) : step (tri a b c) = tri (step a) (step b) (step c) := by
 funext s d; cases s <;> simp only [step,tri] <;> omega
theorem mark_tri (a b c : V) : mark (tri a b c) = tri (mark a) (mark b) (mark c) := by
 funext s d; cases s <;> simp only [mark,tri] <;> omega
theorem step_U (v : V) : step (U v) = U (step v) := by
 funext s d; cases s <;> simp only [step,U,Int.sub_add_cancel,Int.add_sub_cancel] <;> omega
theorem mark_U (v : V) : mark (U v) = U (mark v) := by
 funext s d; cases s <;> simp only [mark,U,Int.sub_add_cancel,Int.add_sub_cancel] <;> omega
theorem T_tri (n : Nat) (a b c : V) : T n (tri a b c) = tri (T n a) (T n b) (T n c) := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [T,ih,step_tri]
theorem T_U (n : Nat) (v : V) : T n (U v) = U (T n v) := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [T,ih,step_U]
theorem T_add (a b : Nat) (v : V) : T (a+b) v = T b (T a v) := by
 induction b with
 | zero => rfl
 | succ b ih => exact congrArg step ih

theorem char5 (v : V) :
 T 5 v = tri (T 3 v) (U (T 2 v)) (T 1 v) := by
 funext s d
 cases s <;> simp only [T,step,tri,U,Int.sub_add_cancel,Int.add_sub_cancel] <;> omega

theorem T_rec (a : Nat) (v : V) : T (a+5) v =
 tri (T (a+3) v) (T (a+2) (U v)) (T (a+1) v) := by
 rw [T_add a 5,char5,T_add a 3,T_add a 2,T_add a 1,T_U,T_U]
theorem lrec (l r k : Nat) : bias (l+5) r k =
 bias (l+3) r k + bias (l+2) r (k+1) + bias (l+1) r k := by
 unfold bias
 rw [T_rec, ←mark_U, ←T_U]
 rfl
theorem rrec (l r k : Nat) : bias l (r+5) k =
 bias l (r+3) k + bias l (r+2) (k+1) + bias l (r+1) k := by
 unfold bias
 rw [T_rec,mark_tri,T_tri]
 rfl
end M
