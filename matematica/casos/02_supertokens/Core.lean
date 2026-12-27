import Lean

set_option autoImplicit false
namespace Supertokens
structure State where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr, DecidableEq

inductive Token where | A | B | C | D deriving Repr, DecidableEq
def get (x : State) : Token → Int
  | .A => x.a | .B => x.b | .C => x.c | .D => x.d
def put (x : State) : Token → Int → State
  | .A, v => {x with a := v} | .B, v => {x with b := v}
  | .C, v => {x with c := v} | .D, v => {x with d := v}
@[simp] theorem get_put (x : State) (t : Token) (v : Int) : get (put x t v) t = v := by cases t <;> rfl
@[simp] theorem put_put (x : State) (t : Token) (v w : Int) : put (put x t v) t w = put x t w := by cases t <;> rfl

def InBounds (m : Nat) (z : Int) := 0 ≤ z ∧ z ≤ 2*(m:Int)
def Good (m : Nat) (x : State) : Prop :=
  InBounds m x.a ∧ InBounds m x.b ∧ InBounds m x.c ∧ InBounds m x.d ∧
  ¬(x.a = x.b ∧ x.b = x.c) ∧ ¬(x.a = x.b ∧ x.b = x.d) ∧
  ¬(x.a = x.c ∧ x.c = x.d) ∧ ¬(x.b = x.c ∧ x.c = x.d)
instance (m : Nat) (z : Int) : Decidable (InBounds m z) := by unfold InBounds; infer_instance
instance (m : Nat) (x : State) : Decidable (Good m x) := by unfold Good; infer_instance

def Adj (m : Nat) (p q : Int) : Prop :=
  p+1=q ∨ q+1=p ∨ (p=0 ∧ q=2*(m:Int)) ∨ (p=2*(m:Int) ∧ q=0)
instance (m : Nat) (p q : Int) : Decidable (Adj m p q) := by unfold Adj; infer_instance
theorem adj_symm {m : Nat} {p q : Int} (h : Adj m p q) : Adj m q p := by unfold Adj at *; omega
inductive Step (m : Nat) : State → State → Prop where
  | move (x : State) (t : Token) (v : Int) (hx : Good m x)
      (hy : Good m (put x t v)) (he : Adj m (get x t) v) : Step m x (put x t v)

inductive Walk (m : Nat) : Nat → State → State → Prop where
  | nil (x : State) : Walk m 0 x x
  | cons {k : Nat} {x y z : State} : Step m x y → Walk m k y z → Walk m (k+1) x z

theorem append {m a b : Nat} {x y z : State} (h : Walk m a x y) (g : Walk m b y z) :
    Walk m (a+b) x z := by
  induction h with
  | nil => simpa using g
  | cons e _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Walk.cons e (ih g)

theorem incSeg (m : Nat) (x : State) (i : Token) (lo : Int) (k : Nat)
    (h : ∀ j : Nat, j ≤ k → Good m (put x i (lo+j))) :
    Walk m k (put x i lo) (put x i (lo+k)) := by
  induction k with
  | zero => simpa using Walk.nil (m:=m) (put x i lo)
  | succ k ih =>
    have w := ih (fun j hj => h j (by omega))
    have e := Step.move (m:=m) (put x i (lo+k)) i (lo+(k+1:Nat))
      (h k (by omega)) (by simpa using h (k+1) (by omega)) (by simp only [get_put]; left; omega)
    have w' := Walk.cons e (Walk.nil _)
    simpa using append w w'

theorem decSeg (m : Nat) (x : State) (i : Token) (lo : Int) (k : Nat)
    (h : ∀ j : Nat, j ≤ k → Good m (put x i (lo+j))) :
    Walk m k (put x i (lo+k)) (put x i lo) := by
  induction k with
  | zero => simpa using Walk.nil (m:=m) (put x i lo)
  | succ k ih =>
    have w := ih (fun j hj => h j (by omega))
    have e := Step.move (m:=m) (put x i (lo+(k+1:Nat))) i (lo+k)
      (h (k+1) (by omega)) (by simpa using h k (by omega)) (by simp only [get_put]; right; left; omega)
    simpa using Walk.cons (by simpa using e) w

def cd (m : Nat) (p q : Int) : Int :=
  if p ≤ q then
    if q-p ≤ 2*(m:Int)+1-(q-p) then q-p else 2*(m:Int)+1-(q-p)
  else if p-q ≤ 2*(m:Int)+1-(p-q) then p-q else 2*(m:Int)+1-(p-q)

theorem cd_self (m : Nat) (z : Int) : cd m z z = 0 := by simp [cd] <;> omega

theorem cd_step {m : Nat} {x y z : Int} (hx : InBounds m x) (hy : InBounds m y)
    (hz : InBounds m z) (h : Adj m x y) : cd m x z ≤ cd m y z + 1 := by
  unfold cd InBounds Adj at *
  split <;> split <;> split <;> split <;> omega

def L (m : Nat) (x y : State) : Int := cd m x.a y.a + cd m x.b y.b + cd m x.c y.c + cd m x.d y.d
theorem L_self (m : Nat) (x : State) : L m x x = 0 := by simp [L,cd_self]
theorem bound_get {m : Nat} {x : State} (h : Good m x) (t : Token) : InBounds m (get x t) := by
  cases t
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
theorem L_step {m : Nat} {x y z : State} (e : Step m x y) (hz : Good m z) :
    L m x z ≤ L m y z + 1 := by
  cases e with
  | move t v hx hy he =>
    have h := cd_step (bound_get hx t) (by simpa using bound_get hy t) (bound_get hz t) he
    cases t <;> simp only [get,put,L] at * <;> omega
theorem walk_bound {m k : Nat} {x y z : State} (w : Walk m k x y) (hz : Good m z) :
    L m x z ≤ k + L m y z := by
  induction w with
  | nil => simp
  | cons e _ ih => have h := L_step e hz; omega
end Supertokens
