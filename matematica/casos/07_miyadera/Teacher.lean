import Lean
set_option autoImplicit false
namespace Teacher
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (true :: ·) ++ (words n).map (false :: ·)
theorem mem_words (w : List Bool) (n : Nat) : w ∈ words n ↔ w.length=n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x xs => cases x <;> simp [words,ih]
def noTriple : List Bool → Bool
  | a::b::c::xs => (!(a==b && b==c)) && noTriple (b::c::xs)
  | _ => true
def surplus (w : List Bool) : Int := w.foldl (fun d b => d+(if b then 1 else -1)) 0
def legal (w : List Bool) : Bool := noTriple w && decide (surplus w=1)
def keys (n : Nat) := (words n).filter legal
theorem mem_keys (w : List Bool) (n : Nat) :
    w ∈ keys n ↔ w.length=n ∧ legal w=true := by simp [keys,mem_words]
def bsign (b : Bool) : Int := if b then 1 else -1
def bias (ws : List (List Bool)) (i : Nat) : Int :=
  ws.foldr (fun w s => bsign (w.getD i false) + s) 0
def hits (ws : List (List Bool)) (i : Nat) (g : Bool) : Int :=
  ws.foldr (fun w s => (if w.getD i false = g then 1 else 0) + s) 0
theorem single_gain (ws : List (List Bool)) (i : Nat) :
    hits ws i true - hits ws i false = bias ws i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((if w.getD i false=true then 1 else 0) + hits ws i true) -
      ((if w.getD i false=false then 1 else 0) + hits ws i false) =
      bsign (w.getD i false) + bias ws i
    cases h : w.getD i false <;> simp [h,bsign] <;> omega
def panel (n : Nat) := (List.range n).map (bias (keys n))
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem nine : panel 9 = [13,5,-1,3,5,3,-1,5,13] := by decide
theorem eleven : panel 11 = [29,11,-3,9,9,3,9,9,-3,11,29] := by decide
-- Exact arithmetic for the upper bound 3*(3/2)*40/((7/4)*(9/10)*0.084*2000)<0.70.
theorem rational_margin : (3*3*40*4*10*1000*10 : Nat) < 7*2*7*9*84*2000 := by decide
#print axioms single_gain
#print axioms mem_keys
#print axioms nine
#print axioms eleven
#print axioms rational_margin
end Teacher
