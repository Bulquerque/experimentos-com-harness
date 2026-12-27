-- Lean 4.12.0 (core only). This formalizes word returns and the finite
-- boundary checks, not the graph-structural theorem in Packing.tex.
namespace FourPacking
abbrev Word := List Nat
def B : Word := [2,1,3,1]
-- h contains at most four previous colors, earliest first.
def run (h : Word) : Word → Option Word
  | [] => some h
  | c :: w =>
    if 1 ≤ c && c ≤ 4 && !(h.reverse.take c).contains c
    then run (((h ++ [c]).reverse.take 4).reverse) w else none
theorem run_append (h x y : Word) :
    run h (x ++ y) = (run h x).bind (fun s => run s y) := by
  induction x generalizing h with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,run]
    split <;> simp_all
def words : List Word :=
  [[2,1,3,1],[4,2,1,3,1],[4,1,2,1,3,1],[2,1,4,2,1,3,1]]
theorem each_return (w : Word) (hw : w ∈ words) : run B w = some B := by
  simp [words] at hw
  rcases hw with h | h | h | h <;> subst w <;> decide
theorem returns_compose (ws : List Word) (ok : ∀ w ∈ ws, w ∈ words) :
    run B ws.join = some B := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change run B (w ++ ws.join) = some B
    rw [run_append, each_return w (ok w (by simp))]
    exact ih (fun u hu => ok u (by simp [hu]))
def sameColorOK (a b d : Nat) : Bool := a != b || a < d
def pairCapsOK (w left right : Word) : Bool :=
  let colors := w ++ left ++ right
  let n := w.length
  let l := left.length
  let side := fun i => if i < n then 0 else if i < n+l then 1 else 2
  let dist := fun (i j : Nat) =>
    if j < n then j-i
    else if i < n then if side j == 1 then i+1 else n-i
    else if side i == side j then 1 else n+1
  (List.range colors.length).all (fun i =>
    1 ≤ colors[i]! && colors[i]! ≤ 4 &&
    (List.range colors.length).all (fun j =>
      j ≤ i || sameColorOK colors[i]! colors[j]! (dist i j)))
def L : List (Word × Word) :=
  [([1,4],[2,1,3,1]),([3,4],[1,2,1,3,1]),([2,3],[1,4,2,1,3,1]),([2,4],[1,3,1,2,1,3,1])]
def R : List (Word × Word) :=
  [([1,2,1,3],[1,2]),([1,2,1,3,1],[2,4]),([1,2,1,3,1,2],[1,4]),([1,2,1,3,1,2,1],[3,4])]
def short : List (Word × Word × Word) :=
  [([2,3],[1,4,1],[2,3]),([3,4],[1,2,1,3],[2,4]),([3,4],[1,2,1,3,1],[2,4]),([3,4],[1,2,1,3,1,2],[1,4])]
theorem left_caps : L.all (fun (extras,w) =>
  pairCapsOK w extras [] && run [] w == some B) = true := by decide
theorem right_caps : R.all (fun (w,extras) =>
  w.head? == some 1 && pairCapsOK ([2,1,3] ++ w) [] extras) = true := by decide
theorem short_caps : short.all (fun (a,w,b) => pairCapsOK w a b) = true := by decide
#print axioms each_return
#print axioms returns_compose
#print axioms left_caps
#print axioms right_caps
#print axioms short_caps
end FourPacking
