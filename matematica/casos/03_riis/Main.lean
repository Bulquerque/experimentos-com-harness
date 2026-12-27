import History
import Win0
import Win1
import Win2
import Win3
import Win4
set_option autoImplicit false
namespace Coin
/-- Multiply a first-win or first-tie count by the mass of all subsequent
completions; unresolved prefixes contribute zero at the horizon. -/
def awarded {α : Type} (countTies : Bool) (d : Int) (f : α → Int) : Leaf α → Int
| .go s => f s
| .win => if countTies then 0 else d
| .tie => if countTies then d else 0
| .lose => 0
def count {α : Type} (T : Trans α) (ties : Bool) : Nat → α → Int
| 0,_ => 0
| n+1,x =>
  let a := awarded ties (den n) (count T ties n)
  agg (a (T x false false)) (a (T x false true)) (a (T x true false)) (a (T x true true))

theorem den_eq_power (n : Nat) : den n = Q^n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [den,ih,Int.pow_succ];exact Int.mul_comm _ _
theorem count_nonneg {α : Type} (T : Trans α) (ties : Bool) (n : Nat) :
    ∀ x, 0 ≤ count T ties n x := by
  induction n with
  | zero => intro _x;exact Int.le_refl _
  | succ k ih =>
    intro x
    have E (e : Leaf α) : 0 ≤ awarded ties (den k) (count T ties k) e := by
      have := den_pos k
      cases e <;> cases ties <;> simp [awarded] <;> first | apply ih | omega
    have a := E (T x false false);have b := E (T x false true)
    have c := E (T x true false);have d := E (T x true true)
    simp only [count,agg];omega

/-- Normalized win and tie masses can only increase when we allow more tosses. -/
theorem count_grows {α : Type} (T : Trans α) (ties : Bool) (n : Nat) :
    ∀ x, Q * count T ties n x ≤ count T ties (n+1) x := by
  induction n with
  | zero =>
    intro x
    change Q*0 ≤ count T ties 1 x
    simpa using count_nonneg T ties 1 x
  | succ k ih =>
    intro x
    have E (e : Leaf α) : Q*awarded ties (den k) (count T ties k) e ≤
          awarded ties (den (k+1)) (count T ties (k+1)) e := by
      cases e <;> cases ties <;> simp [awarded,den] <;> apply ih
    have a := E (T x false false);have b := E (T x false true)
    have c := E (T x true false);have d := E (T x true true)
    change Q * agg _ _ _ _ ≤ agg _ _ _ _
    unfold agg
    simp only [Q] at a b c d ⊢
    omega

/-- Numerator identity for count of wins and count of ties, with all
unresolved prefixes credited zero in the half-tie convention. -/
theorem twice_first_win_plus_ties {α : Type} (T : Trans α) (n : Nat) :
    ∀ x, 2*count T false n x + count T true n x = score T n x + den n := by
  induction n with
  | zero => intro _x;rfl
  | succ n ih =>
    intro x
    have E (e : Leaf α) :
      2*awarded false (den n) (count T false n) e + awarded true (den n) (count T true n) e =
         value (den n) (score T n) e + den n := by
      cases e with
      | go z => exact ih z
      | win => simp [awarded,value]; omega
      | tie => simp [awarded,value]
      | lose => simp [awarded,value] <;> omega
    have a := E (T x false false);have b := E (T x false true)
    have c := E (T x true false);have d := E (T x true true)
    simp only [count,score,step,den,agg,Q]
    omega
/-- A finite horizon at which the literal independent-stream win mass plus
half the tie mass is already above 1/2, counting unresolved games as losses. -/
def Wins (u v : Word) :=
  ∃ n, let T := fullRace u v
       den n < 2*count T false n ([],[]) + count T true n ([],[])
theorem from_strict {u v : Word} (p : StrictWin u v) : Wins u v := by
  obtain ⟨n,h⟩ := p
  refine ⟨n,?_⟩
  change _ < 2*count (fullRace u v) _ _ _ + _
  rw [twice_first_win_plus_ties]
  omega

def A : Word := M0.r.reverse
def B : Word := M1.r.reverse
def C : Word := M2.r.reverse
def D : Word := M3.r.reverse
def E : Word := M4.r.reverse
def profile (w : Word) : List (Nat × Nat) :=
  ((List.range w.length).map (·+1)).filterMap (fun k =>
    if (w.take k).isSuffixOf w then some (k,(w.take k).count true) else none)
def Distinct {α : Type} [BEq α] : List α → Bool
| [] => true
| h::t => !t.contains h && Distinct t
def FiveAtMost (n : Nat) :=
  ∃ a b c d e : Word, ([a,b,c,d,e].map List.length).all (fun k => 0<k && k≤n) = true ∧
  Distinct [a,b,c,d,e] = true ∧ Distinct ([a,b,c,d,e].map profile) = true ∧
  Wins a b ∧ Wins b c ∧ Wins c d ∧ Wins d e ∧ Wins e a
theorem witness_words : [A,B,C,D,E].map List.length=[11,7,9,10,10] := by decide
theorem win_cycle : Wins A B ∧ Wins B C ∧ Wins C D ∧ Wins D E ∧ Wins E A := by
  exact ⟨from_strict (win_full M0 M1 (by decide) (by decide) win0),
    from_strict (win_full M1 M2 (by decide) (by decide) win1),
    from_strict (win_full M2 M3 (by decide) (by decide) win2),
    from_strict (win_full M3 M4 (by decide) (by decide) win3),
    from_strict (win_full M4 M0 (by decide) (by decide) win4)⟩
theorem riis_five_at_most_eleven : FiveAtMost 11 :=
  ⟨A,B,C,D,E,by decide,by decide,by decide,win_cycle⟩
#print axioms twice_first_win_plus_ties
#print axioms riis_five_at_most_eleven
end Coin
