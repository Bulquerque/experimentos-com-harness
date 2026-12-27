import Model
set_option autoImplicit false
namespace Coin
/-- Chronological, unbounded histories. The test is directly Lean's suffix
test, on the complete history after the next toss. No automaton convention
or user-supplied transition table occurs in the stated race. -/
def fullNext (word history : Word) (b : Bool) : Option Word :=
  if word.isSuffixOf (history++[b]) then none else some (history++[b])
def fullRace (u v : Word) : Trans (Word × Word) :=
  fun (h,k) a b => pair (fullNext u h a) (fullNext v k b)
def norm (r h : Word) : Mem r := ⟨h.reverse.take (r.length-1),by simp;omega⟩
theorem suffix_window (r h : Word) (b : Bool) (nonempty : r ≠ []) :
    r.reverse.isSuffixOf (h++[b])=true ↔ b::(norm r h).val = r := by
  rw [List.isSuffixOf_iff_suffix]
  have rc (l : Word) : r.reverse <:+ l ↔ r <+: l.reverse := by
    constructor
    · intro hh;simpa using hh.reverse
    · intro hh;simpa using hh.reverse
  rw [rc,List.prefix_iff_eq_take,List.reverse_append]
  cases r with
  | nil => contradiction
  | cons c cs => simp [norm, List.take_succ_cons, eq_comm]
theorem norm_step (r h : Word) (b : Bool) (nonempty : r ≠ []) :
    next r (norm r h) b = (fullNext r.reverse h b).map (norm r) := by
  unfold next fullNext
  by_cases hit : r.reverse.isSuffixOf (h++[b])=true
  · rw [if_pos ((suffix_window r h b nonempty).mp hit),if_pos hit]
    rfl
  · rw [if_neg (fun e => hit ((suffix_window r h b nonempty).mpr e)),if_neg hit]
    congr 1
    apply Subtype.ext
    change (b::h.reverse.take (r.length-1)).take (r.length-1) = (h++[b]).reverse.take (r.length-1)
    rw [List.reverse_append];simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
    generalize r.length-1=k
    cases k with
    | zero => rfl
    | succ k => simp [List.take_succ_cons,List.take_take] <;> omega

theorem full_score (r s : Word) (hr : r≠[]) (hs : s≠[]) (n : Nat) :
    ∀ h k, score (fullRace r.reverse s.reverse) n (h,k) =
      score (literal r s) n (norm r h,norm s k) := by
  induction n with
  | zero => intro h k;rfl
  | succ n ih =>
    intro h k
    have E (a b : Bool) :
        value (den n) (score (fullRace r.reverse s.reverse) n)
           (pair (fullNext r.reverse h a) (fullNext s.reverse k b)) =
        value (den n) (score (literal r s) n)
           (pair (next r (norm r h) a) (next s (norm s k) b)) := by
      rw [norm_step r h a hr,norm_step s k b hs]
      cases fullNext r.reverse h a with
      | none => cases fullNext s.reverse k b <;> rfl
      | some x =>
        cases fullNext s.reverse k b with
        | none => rfl
        | some y => exact ih x y
    simp only [score,step,fullRace,literal,E]

/-- A fixed finite prefix suffices, regardless of how unresolved races
continue. Return true exactly when the signed pessimistic comparison has
some positive finite horizon. -/
def StrictWin (u v : Word) : Prop := ∃ n, 0 < score (fullRace u v) n ([],[])

theorem win_full (m m' : Machine) (hr : m.r ≠ []) (hs : m'.r ≠ [])
    (p : 0 < score (literal m.r m'.r) K (fresh m.r,fresh m'.r)) :
    StrictWin m.r.reverse m'.r.reverse := by
  refine ⟨K,?_⟩
  rw [full_score m.r m'.r hr hs K [] []]
  have empty (r : Word) : norm r [] = fresh r := by apply Subtype.ext; simp [norm,fresh]
  simpa only [empty] using p
#print axioms full_score
#print axioms win_full
end Coin
