import Transfer
set_option autoImplicit false
namespace M
def bit (x : Bool) : Int := if x then 1 else -1
def surplus : List Bool → Int
| [] => 0
| b::xs => bit b + surplus xs
def notriple : List Bool → Bool
| a::b::c::xs => !(a==b && b==c) && notriple (b::c::xs)
| _ => true
def pre : St → List Bool
| .e => [] | .t => [true] | .tt => [true,true]
| .f => [false] | .ff => [false,false]
def next : St → Bool → Option St
| .e,true => some .t | .e,false => some .f
| .t,true => some .tt | .t,false => some .f
| .tt,true => none | .tt,false => some .f
| .f,true => some .t | .f,false => some .ff
| .ff,true => some .t | .ff,false => none
def wt (s : St) (d : Int) (w : List Bool) : Int :=
 if notriple (pre s ++ w) && decide (surplus w=d) then 1 else 0
def legal (w : List Bool) : Bool := notriple w && decide (surplus w=1)
theorem wt_key (w : List Bool) : wt .e 1 w = if legal w then 1 else 0 := rfl
theorem no_trans (s : St) (b : Bool) (w : List Bool) :
 notriple (pre s ++ b::w) = match next s b with
 | none => false
 | some x => notriple (pre x ++ w) := by
 cases s <;> cases b <;> cases w with
 | nil => decide
 | cons a w => cases a <;> rfl

theorem wt_one (s : St) (b : Bool) (w : List Bool) (d : Int) :
 wt s d (b::w) = match next s b with
 | none => 0
 | some x => wt x (d-bit b) w := by
 unfold wt; rw [no_trans]; cases h:next s b with
 | none => simp
 | some x =>
  have eq : surplus (b::w)=d ↔ surplus w = d-bit b := by simp only [surplus]; omega
  simp [eq]

-- Sum over all words. The two branches are disjoint and exhaustive.
def words : Nat → List (List Bool)
| 0 => [[]]
| n+1 => (words n).map (true :: ·) ++ (words n).map (false :: ·)
theorem words_mem (w : List Bool) (n : Nat) : w∈words n ↔ w.length=n := by
 induction n generalizing w with
 | zero => cases w <;> simp [words]
 | succ n ih => cases w with
   | nil => simp [words]
   | cons b w => cases b <;> simp [words,ih]
def isum : List Int → Int | [] => 0 | a::p => a+isum p
def count (n : Nat) (f : List Bool → Int) : Int :=
 isum ((words n).map f)
theorem mapSumAppend {α : Type} (xs ys : List α) (f : α→Int) :
 isum ((xs++ys).map f) = isum (xs.map f) + isum (ys.map f) := by
 induction xs with
 | nil => simp [isum]
 | cons x xs ih =>
   change f x + isum ((xs++ys).map f) = (f x + isum (xs.map f)) + isum (ys.map f)
   rw [ih]; omega
theorem count_succ (n : Nat) (f : List Bool→Int) :
 count (n+1) f = count n (fun w=>f (true::w)) + count n (fun w=>f (false::w)) := by
 simp only [count,words,mapSumAppend,List.map_map,Function.comp_def]
theorem count_zero (n : Nat) : count n (fun _=>0) = 0 := by
 induction n with
 | zero => rfl
 | succ n ih => rw [count_succ,ih];rfl
theorem count_sub (n : Nat) (f g : List Bool→Int) :
 count n (fun w=>f w-g w) = count n f - count n g := by
 induction n generalizing f g with
 | zero => simp [count,words,isum]
 | succ n ih => rw [count_succ,count_succ n f,count_succ n g,ih,ih];omega
theorem count_neg (n : Nat) (f : List Bool→Int) :
 count n (fun w=> -f w) = - count n f := by
 have h:=count_sub n (fun _=>0) f
 simpa [count_zero] using h

theorem count_key (r : Nat) (s : St) (d : Int) :
 count r (fun w=>wt s d w) = T r (finV 0) s d := by
 induction r generalizing d s with
 | zero => cases s <;> simp [count,words,isum,wt,pre,notriple,surplus,T,finV,W,eq_comm]
 | succ r ih =>
   rw [count_succ]
   cases s <;> simp only [wt_one,next,bit,Bool.false_eq_true,ite_true,ite_false,Int.sub_neg,
                          count_zero,ih,T,step,Int.zero_add,Int.add_zero]
def marginal (w : List Bool) (i : Nat) : Int := bit (w.getD i false)
theorem first_true (w : List Bool) : marginal (true::w) 0 = 1 := rfl
theorem first_false (w : List Bool) : marginal (false::w) 0 = -1 := rfl
theorem later (b : Bool) (w : List Bool) (l : Nat) : marginal (b::w) (l+1) = marginal w l := rfl

theorem minus_one_mul (a : Int) : (-1)*a = -a := by omega

theorem count_mark (l r : Nat) (s : St) (d : Int) :
 count (r+1+l) (fun w=>marginal w l * wt s d w) = T l (mark (T r (finV 0))) s d := by
 induction l generalizing d s with
 | zero =>
   rw [Nat.add_zero,count_succ]
   have ht := count_key r .t (d-1)
   have htt := count_key r .tt (d-1)
   have hf := count_key r .f (d+1)
   have hff := count_key r .ff (d+1)
   cases s <;> simp only [first_true,first_false,wt_one,next,bit,Bool.false_eq_true,
     ite_true,ite_false,Int.sub_neg,Int.one_mul,minus_one_mul,Int.mul_zero,
     count_neg,count_zero,T,mark] <;> first | (simp only [ht,htt,hf,hff,Int.zero_add,Int.add_zero]; omega) | omega
 | succ l ih =>
   rw [show r+1+(l+1)=(r+1+l)+1 by omega,count_succ]
   cases s <;> simp only [later,wt_one,next,bit,Bool.false_eq_true,ite_true,ite_false,
     Int.sub_neg,Int.mul_zero,count_zero,ih,T,step,Int.add_zero,Int.zero_add]

def hits (n i : Nat) (b : Bool) : Int :=
 count n (fun w => if w.getD i false = b then wt .e 1 w else 0)

theorem hits_diff (l r : Nat) :
 hits (r+1+l) l true - hits (r+1+l) l false = bias l r 0 := by
 unfold hits; rw [←count_sub]
 have eq : (fun w : List Bool => (if w.getD l false = true then wt .e 1 w else 0) -
            (if w.getD l false = false then wt .e 1 w else 0)) =
      (fun w=>marginal w l * wt .e 1 w) := by
   funext w; unfold marginal bit; cases w.getD l false <;> simp
 rw [eq,count_mark];rfl
end M
