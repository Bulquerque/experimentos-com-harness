import Std
set_option autoImplicit false
set_option maxRecDepth 12000
namespace Coin
/-- One step of a two-player race: transient, or signed payoff at first finish. -/
inductive Leaf (α : Type) where | go (s : α) | win | tie | lose deriving Repr, DecidableEq
def value {α : Type} (d : Int) (f : α → Int) : Leaf α → Int
| .go s => f s | .win => d | .tie => 0 | .lose => -d
abbrev S : Int := 1000000000000
abbrev Q : Int := 62500000000
abbrev K : Nat := 2000000000000
/-- Two independent tosses: 0 has weight 154641, 1 has weight 95359, out of 250000. -/
def agg (a b c d : Int) : Int := 23913838881*a + 14746411119*b + 14746411119*c + 9093338881*d
theorem weights_ok :
 (154641:Int)^2=23913838881 ∧ 154641*(95359:Int)=14746411119 ∧
 (95359:Int)^2=9093338881 ∧ (250000:Int)^2=Q ∧ agg 1 1 1 1=Q := by decide
abbrev Trans (α : Type) := α → Bool → Bool → Leaf α
def step {α : Type} (T : Trans α) (d : Int) (f : α → Int) (x : α) : Int :=
  agg (value d f (T x false false)) (value d f (T x false true))
      (value d f (T x true false)) (value d f (T x true true))
def den : Nat → Int | 0 => 1 | n+1 => Q * den n
theorem den_pos : ∀ n, 0<den n := by
  intro n;induction n with
  | zero => decide
  | succ k ih => exact Int.mul_pos (by decide) ih
/-- Exact weighted sum over paired toss sequences. If still unresolved at
the horizon, assign -1 (the worst possible eventual payoff). Already
finished outcomes range over every completion, with denominator den n. -/
def score {α : Type} (T : Trans α) : Nat → α → Int
| 0,_ => -1
| n+1,x => step T (den n) (score T n) x
/-- Downward-rounded score in units of S; never used as a floating estimate. -/
def floorScore {α : Type} (T : Trans α) : Nat → α → Int
| 0,_ => -S
| n+1,x => step T S (floorScore T n) x / Q
theorem floor_below_exact {α : Type} (T : Trans α) (n : Nat) :
    ∀ x, floorScore T n x * den n ≤ S*score T n x := by
  induction n with
  | zero => intro _x;change (-S)*1 ≤ S*(-1);decide
  | succ n ih =>
    intro x
    have db : 0≤den n := Int.le_of_lt (den_pos n)
    have each (e : Leaf α) : value S (floorScore T n) e * den n ≤
                            S * value (den n) (score T n) e := by
      cases e with
      | go z => exact ih z
      | win => exact Int.le_refl _
      | tie => simp [value]
      | lose => simp [value,Int.neg_mul,Int.mul_neg]
    have h1 := each (T x false false);have h2 := each (T x false true)
    have h3 := each (T x true false);have h4 := each (T x true true)
    have ag : step T S (floorScore T n) x * den n ≤ S * step T (den n) (score T n) x := by
      unfold step agg
      simp only [Int.add_mul,Int.mul_assoc,Int.mul_add]
      simp only [S] at h1 h2 h3 h4 ⊢
      omega
    have d : (step T S (floorScore T n) x / Q) * Q ≤ step T S (floorScore T n) x := by unfold Q;omega
    have a := Int.mul_le_mul_of_nonneg_right d db
    change _ * (Q * den n) ≤ _
    rw [← Int.mul_assoc]
    exact Int.le_trans a ag

/-- A uniform strict residual of 1 unit per step is a finite-time lower
certificate. No numerical convergence assumption is needed. -/
theorem strict_lower {α : Type} (T : Trans α) (H : α → Int)
    (upper : ∀ x, H x ≤ S) (res : ∀ x, Q*(H x+1) ≤ step T S H x) :
    ∀ n, n≤K → ∀ x, H x + (n:Int) - K ≤ floorScore T n x := by
  intro n
  induction n with
  | zero => intro _ x;change H x+0-K ≤ -S;have hh := upper x;simp only [S,K] at hh ⊢;omega
  | succ n ih =>
    intro hn x
    have nK : n ≤ K := Nat.le_of_succ_le hn
    have each (e : Leaf α) : value S H e + (n:Int)-K ≤ value S (floorScore T n) e := by
      cases e with
      | go z => exact ih nK z
      | win => simp only [value]; omega
      | tie => simp only [value]; omega
      | lose => simp only [value]; omega
    have a := each (T x false false);have b := each (T x false true)
    have c := each (T x true false);have d := each (T x true true)
    have t := res x
    unfold step agg at t
    change H x + (↑(n+1):Int) - K ≤ step T S (floorScore T n) x / Q
    unfold step agg
    simp only [Q,K] at a b c d t hn ⊢
    omega

theorem positive_finite_score {α : Type} (T : Trans α) (H : α → Int)
    (upper : ∀ x, H x ≤ S) (res : ∀ x, Q*(H x+1) ≤ step T S H x)
    (x : α) (pos : 0<H x) : 0<score T K x := by
  have low := strict_lower T H upper res K (by omega) x
  have good : 0<floorScore T K x := by omega
  have prod := Int.mul_pos good (den_pos K)
  have exa := floor_below_exact T K x
  unfold S at exa;omega
#print axioms positive_finite_score
end Coin
