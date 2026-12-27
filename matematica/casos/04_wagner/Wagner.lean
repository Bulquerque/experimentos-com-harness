import Std

/- The literal finite, simple, undirected question on page 465 of
   A. El Zein and M. Mortada, Australas. J. Combin. 95 (2026), 459-467. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
namespace Wagner

abbrev V := Fin 8
abbrev C := Fin 5

private theorem casesV : ∀ j : V, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by decide
private instance existsV (p : V → Prop) [DecidablePred p] : Decidable (∃ x : V, p x) :=
  decidable_of_iff (p 0 ∨ p 1 ∨ p 2 ∨ p 3 ∨ p 4 ∨ p 5 ∨ p 6 ∨ p 7) (by
    constructor
    · rintro (h|h|h|h|h|h|h|h)
      all_goals exact ⟨_,h⟩
    · rintro ⟨x,h⟩
      rcases casesV x with hx|hx|hx|hx|hx|hx|hx|hx <;> subst x <;> simp_all)

def Adj (a b : V) : Prop :=
  (a.val+1)%8=b.val ∨ (b.val+1)%8=a.val ∨ (a.val+4)%8=b.val
instance : DecidableRel Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

abbrev Simple {T : Type} (a : T → T → Prop) :=
  (∀ x y, a x y ↔ a y x) ∧ (∀ x, ¬a x x)
abbrev DegreeThree {T : Type} (a : T → T → Prop) (x : T) :=
  ∃ i j k, i≠j ∧ i≠k ∧ j≠k ∧ ∀ y, a x y ↔ y=i ∨ y=j ∨ y=k
abbrev Subcubic {T : Type} (a : T → T → Prop) :=
  ∀ x i j k l, a x i → a x j → a x k → a x l →
    i=j ∨ i=k ∨ i=l ∨ j=k ∨ j=l ∨ k=l
abbrev Triangle {T : Type} (a : T → T → Prop) (x : T) :=
  ∃ i j, x≠i ∧ x≠j ∧ i≠j ∧ a x i ∧ a i j ∧ a j x
abbrev Square {T : Type} (a : T → T → Prop) (x : T) :=
  ∃ i j k, x≠i ∧ x≠j ∧ x≠k ∧ i≠j ∧ i≠k ∧ j≠k ∧ a x i ∧ a i j ∧ a j k ∧ a k x

theorem simple : Simple Adj := by decide
theorem degrees : ∀ x : V, DegreeThree Adj x := by decide
theorem subcubic : Subcubic Adj := by decide
theorem every_square : ∀ x : V, Square Adj x := by decide
theorem no_triangles : ∀ x : V, ¬Triangle Adj x := by decide

inductive Walk {T : Type} (a : T → T → Prop) : Nat → T → T → Prop where
  | nil (x : T) : Walk a 0 x x
  | cons {n x y z} (xy : a x y) (rest : Walk a n y z) : Walk a (n+1) x z

theorem path1 {x y : V} (a : Adj x y) : Walk Adj 1 x y := .cons a (.nil y)
theorem diameter_le_two : ∀ x y : V, x≠y → Walk Adj 1 x y ∨ Walk Adj 2 x y := by
  have cert : ∀ x y : V, x≠y → Adj x y ∨ ∃ z : V, Adj x z ∧ Adj z y := by decide
  intro x y ne
  rcases cert x y ne with h | ⟨z,xz,zy⟩
  · exact .inl (path1 h)
  · exact .inr (.cons xz (path1 zy))

/-- Distinct vertices of the same colour admit no walk of length at most the
    corresponding packing threshold. This is equivalent to graph distance
    strictly greater than the threshold; it also covers disconnected graphs. -/
def threshold (c : C) : Nat := if c.val=0 then 1 else 2
def Pack {T : Type} (a : T → T → Prop) (c : T → C) :=
  ∀ {x y n}, x≠y → c x=c y → Walk a n x y → threshold (c x) < n

def tally (f : V → Bool) : Nat :=
  (f 0).toNat+(f 1).toNat+(f 2).toNat+(f 3).toNat+
  (f 4).toNat+(f 5).toNat+(f 6).toNat+(f 7).toNat
def tab (a b c d e f g h : Bool) (i : V) : Bool :=
  [a,b,c,d,e,f,g,h][i.val]!
theorem tab_eta (p : V → Bool) :
    tab (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)=p := by
  funext i
  have q : ∀ j : V, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by decide
  rcases q i with h|h|h|h|h|h|h|h <;> subst i <;> rfl

abbrev Indep (p : V → Bool) := ∀ x y, Adj x y → p x=true → p y≠true
abbrev Single (p : V → Bool) := ∀ x y, x≠y → p x=true → p y≠true

theorem indep_bound (p : V → Bool) (hp : Indep p) : tally p ≤ 3 := by
  have cert : ∀ a b c d e f g h : Bool,
    Indep (tab a b c d e f g h) → tally (tab a b c d e f g h) ≤ 3 := by decide
  rw [← tab_eta p] at hp ⊢
  exact cert _ _ _ _ _ _ _ _ hp

theorem single_bound (p : V → Bool) (hp : Single p) : tally p ≤ 1 := by
  have cert : ∀ a b c d e f g h : Bool,
    Single (tab a b c d e f g h) → tally (tab a b c d e f g h) ≤ 1 := by decide
  rw [← tab_eta p] at hp ⊢
  exact cert _ _ _ _ _ _ _ _ hp

def flag (c : V → C) (k : C) (v : V) : Bool := decide (c v=k)
theorem oneflag (x : C) : (decide (x=0)).toNat+(decide (x=1)).toNat+
    (decide (x=2)).toNat+(decide (x=3)).toNat+(decide (x=4)).toNat = 1 := by
  revert x; decide
theorem sum_eight (c : V → C) :
    tally (flag c 0)+tally (flag c 1)+tally (flag c 2)+tally (flag c 3)+tally (flag c 4)=8 := by
  have h0:=oneflag (c 0); have h1:=oneflag (c 1); have h2:=oneflag (c 2); have h3:=oneflag (c 3)
  have h4:=oneflag (c 4); have h5:=oneflag (c 5); have h6:=oneflag (c 6); have h7:=oneflag (c 7)
  unfold tally flag
  omega

theorem not_pack : ¬ ∃ c : V → C, Pack Adj c := by
  rintro ⟨c,hc⟩
  have low : Indep (flag c 0) := by
    intro x y e hx hy
    have ne : x≠y := by intro t; subst y; exact simple.2 _ e
    have x0 : c x=0 := of_decide_eq_true hx
    have y0 : c y=0 := of_decide_eq_true hy
    have h:=hc ne (x0.trans y0.symm) (path1 e)
    simp [x0,threshold] at h
  have high (k : C) (hk : k.val≠0) : tally (flag c k) ≤ 1 := by
    apply single_bound
    intro x y ne hx hy
    have xk : c x=k := of_decide_eq_true hx
    have yk : c y=k := of_decide_eq_true hy
    rcases diameter_le_two x y ne with w|w <;>
      have h:=hc ne (xk.trans yk.symm) w <;> simp [xk,threshold,hk] at h
  have a:=indep_bound _ low
  have b:=high 1 (by decide);have d:=high 2 (by decide)
  have e:=high 3 (by decide);have f:=high 4 (by decide)
  have s:=sum_eight c
  omega

/-- Negative answer to the FIRST question in the authors' Problem 1.
    No 2-saturation hypothesis occurs in this published question. -/
theorem negative_answer :
    ¬ (∀ (n : Nat) (a : Fin n → Fin n → Prop), Simple a → Subcubic a →
       (∀ x, DegreeThree a x → Triangle a x ∨ Square a x) →
       ∃ c : Fin n → C, Pack a c) := by
  intro all
  exact not_pack (all 8 Adj simple subcubic (fun x _ => .inr (every_square x)))

#print axioms negative_answer
#print axioms not_pack
#print axioms degrees
#print axioms no_triangles
end Wagner
