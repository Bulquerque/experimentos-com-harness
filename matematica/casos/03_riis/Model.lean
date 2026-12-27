import Score
set_option autoImplicit false
namespace Coin
abbrev Word := List Bool
/-- r is the REVERSED target. A history stores most recent toss first,
retaining at most length(target)-1 tosses. If the new suffix matches,
stop immediately; otherwise discard only letters outside the next window. -/
abbrev Mem (r : Word) := {h : Word // h.length ≤ r.length-1}
def fresh (r : Word) : Mem r := ⟨[],by simp⟩
def next (r : Word) (h : Mem r) (b : Bool) : Option (Mem r) :=
  if b::h.val = r then none else some ⟨(b::h.val).take (r.length-1),by simp;omega⟩
def pair {α β : Type} : Option α → Option β → Leaf (α × β)
| none,none => .tie
| none,some _ => .win
| some _,none => .lose
| some a,some b => .go (a,b)
def literal (r s : Word) : Trans (Mem r × Mem s) :=
  fun (u,v) a b => pair (next r u a) (next s v b)
def raw (r h : Word) (b : Bool) : Option Word :=
  if b::h=r then none else some ((b::h).take (r.length-1))
/-- Every history up to this depth, oldest-bit generation order is immaterial. -/
def every (f : Word → Bool) : Nat → Word → Bool
| 0,pre => f pre
| n+1,pre => f pre && every f n (pre++[false]) && every f n (pre++[true])
theorem every_sound (f : Word → Bool) (n : Nat) : ∀ pre, every f n pre=true →
    ∀ h : Word, h.length≤n → f (pre++h)=true := by
  induction n with
  | zero =>
    intro pre ok h len
    have he : h=[] := List.length_eq_zero.mp (by omega)
    subst h;simpa [every] using ok
  | succ n ih =>
    intro pre ok h len
    simp only [every,Bool.and_eq_true] at ok
    cases h with
    | nil => simpa using ok.1.1
    | cons b bs =>
      have l : bs.length≤n := by simpa using len
      cases b
      · simpa [List.append_assoc] using ih (pre++[false]) ok.1.2 bs l
      · simpa [List.append_assoc] using ih (pre++[true]) ok.2 bs l

structure Machine where
  r : Word
  n : Nat
  cl : Word → Nat
  advance : Nat → Bool → Option Nat
def chk (m : Machine) (h : Word) : Bool :=
  m.cl h < m.n &&
  (raw m.r h false).map m.cl == m.advance (m.cl h) false &&
  (raw m.r h true).map m.cl == m.advance (m.cl h) true
def verified (m : Machine) := every (chk m) (m.r.length-1) [] = true
theorem model_check (m : Machine) (M : verified m) (h : Mem m.r) :
    m.cl h.val < m.n ∧ ∀ b : Bool,
    (next m.r h b).map (fun hh => m.cl hh.val) = m.advance (m.cl h.val) b := by
  have c := every_sound (chk m) _ [] M h.val h.property
  simp only [List.nil_append,chk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  refine ⟨c.1.1,?_⟩
  intro b
  have H : (raw m.r h.val b).map m.cl = m.advance (m.cl h.val) b := by
    cases b
    · exact c.1.2
    · exact c.2
  rw [←H]
  unfold raw next
  split <;> rfl

def reduced (m m' : Machine) : Trans (Nat × Nat) :=
  fun (i,j) a b => pair (m.advance i a) (m'.advance j b)
theorem value_pair {α β : Type} (f : α → Nat) (g : β → Nat) (H : Nat×Nat→Int) (d : Int)
    (x : Option α) (y : Option β) :
    value d (fun p => H (f p.1,g p.2)) (pair x y) =
      value d H (pair (x.map f) (y.map g)) := by cases x <;> cases y <;> rfl
theorem race_certificate (m m' : Machine) (hm : verified m) (hm' : verified m')
    (H : Nat×Nat → Int)
    (bounds : ∀ i : Fin m.n, ∀ j : Fin m'.n, H (i.val,j.val) ≤ S)
    (strict : ∀ i : Fin m.n, ∀ j : Fin m'.n,
      Q*(H (i.val,j.val)+1) ≤ step (reduced m m') S H (i.val,j.val))
    (pos : 0 < H (m.cl [],m'.cl [])) :
    0 < score (literal m.r m'.r) K (fresh m.r, fresh m'.r) := by
  let P : Mem m.r × Mem m'.r → Int := fun (u,v) => H (m.cl u.val,m'.cl v.val)
  apply positive_finite_score _ P
  · intro ⟨u,v⟩
    exact bounds ⟨_,(model_check m hm u).1⟩ ⟨_,(model_check m' hm' v).1⟩
  · intro ⟨u,v⟩
    have su := model_check m hm u
    have sv := model_check m' hm' v
    have proof := strict ⟨_,su.1⟩ ⟨_,sv.1⟩
    change Q * (H (_,_)+1) ≤ _
    have e (a b : Bool) : value S P (pair (next m.r u a) (next m'.r v b)) =
        value S H (pair (m.advance (m.cl u.val) a) (m'.advance (m'.cl v.val) b)) := by
      rw [←su.2 a,←sv.2 b]
      exact value_pair (fun x : Mem m.r => m.cl x.val) (fun x : Mem m'.r => m'.cl x.val) H S _ _
    unfold step literal
    simp only [e]
    exact proof
  · exact pos
#print axioms race_certificate
end Coin
