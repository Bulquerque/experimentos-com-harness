import Std
set_option autoImplicit false
namespace London
structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬adj x x
structure Emb {V W : Type} (H : Graph V) (G : Graph W) where
  f : V → W
  inj : ∀ {a b}, f a=f b → a=b
  edge : ∀ {a b}, H.adj a b → G.adj (f a) (f b)
@[simp] theorem emb_eq {V W : Type} {H : Graph V} {G : Graph W} (e : Emb H G) (a b : V) :
    e.f a = e.f b ↔ a=b := ⟨e.inj,fun h => congrArg e.f h⟩
def Emb.id {V : Type} (G : Graph V) : Emb G G := ⟨(fun x => x),fun h => h,fun h => h⟩
def Emb.trans {V W Z : Type} {G : Graph V} {H : Graph W} {J : Graph Z}
    (a : Emb G H) (b : Emb H J) : Emb G J := ⟨b.f ∘ a.f,fun h => a.inj (b.inj h),fun h => b.edge (a.edge h)⟩
structure Matching {V : Type} (G : Graph V) where
  rel : V → V → Prop
  symm : ∀ {x y}, rel x y → rel y x
  sub : ∀ {x y}, rel x y → G.adj x y
  unique : ∀ {x y z}, rel x y → rel x z → y=z
def incident {V : Type} {G : Graph V} (M : Matching G) (x : V) := ∃ y, M.rel x y
def grow {V : Type} (G : Graph V) (M : Matching G) : Graph (Option V) where
  adj a b := match a,b with
    | some x,some y => G.adj x y ∧ ¬M.rel x y
    | none,some y => incident M y | some x,none => incident M x | none,none => False
  symm := by intro a b h; cases a <;> cases b <;> first | exact h | exact ⟨G.symm h.1,fun m => h.2 (M.symm m)⟩
  irrefl := by intro x; cases x with
               | none => exact id
               | some v => exact fun h => G.irrefl _ h.1

/-- Boolean choice is modeled by a symmetric split predicate and its actual
complement; neither discards any edge before Chooser chooses. -/
structure Cut (V : Type) where
  rel : V → V → Prop
  symm : ∀ x y, rel x y ↔ rel y x
def side {V : Type} (G : Graph V) (c : Cut V) (b : Bool) : Graph V where
  adj x y := G.adj x y ∧ (if b then c.rel x y else ¬c.rel x y)
  symm := by intro x y h;refine ⟨G.symm h.1,?_⟩; rw [← c.symm x y];exact h.2
  irrefl := fun x h => G.irrefl x h.1
abbrev Goal := {V : Type} → Graph V → Prop
/-- A strategy forcing P at the indicated finite round, for both decisions. -/
def Can (P : Goal) : Nat → {V : Type} → Graph V → Prop
| 0,_,G => P G
| n+1,_,G => ∃ M : Matching G, ∃ c : Cut _, ∀ b, Can P n (side (grow G M) c b)
theorem can_seq (P Q : Goal) (a b : Nat)
    (h : ∀ {V} (G : Graph V), P G → Can Q b G) :
    ∀ {V} (G : Graph V), Can P a G → Can Q (b+a) G := by
  induction a with
  | zero => intro V G hp;exact h G hp
  | succ a ih =>
    intro V G hp
    obtain ⟨m,c,hh⟩ := hp
    exact ⟨m,c,fun bit => ih _ (hh bit)⟩
def Has {U : Type} (H : Graph U) : Goal := fun G => Nonempty (Emb H G)

def model (P I A : Type) : Graph (Sum (P×I) A) where
  adj x y := match x,y with
    | .inl (p,_),.inl (q,_) => p≠q
    | .inl _,.inr _ | .inr _,.inl _ => True
    | .inr _,.inr _ => False
  symm := by intro x y; cases x <;> cases y <;> simp_all; exact Ne.symm
  irrefl := by intro x; cases x <;> simp

def partite (P I : Type) : Graph (P×I) := ⟨fun x y => x.1≠y.1,Ne.symm,by simp⟩
def clique (k : Nat) : Graph (Fin k) := ⟨(·≠·),Ne.symm,by simp⟩

theorem matching_pairs {Z V : Type} (G : Graph V) (l r : Z → V)
    (li : ∀ {x y}, l x=l y → x=y) (ri : ∀ {x y}, r x=r y → x=y)
    (sep : ∀ x y,l x≠r y) (edge : ∀ i, G.adj (l i) (r i)) :
    ∃ M : Matching G, (∀ x y, M.rel x y ↔
      (∃ i,x=l i ∧ y=r i) ∨ (∃ i,x=r i ∧ y=l i)) := by
  let R x y := (∃ i,x=l i ∧ y=r i) ∨ (∃ i,x=r i ∧ y=l i)
  refine ⟨⟨R,?_,?_,?_⟩, fun _ _ => Iff.rfl⟩
  · intro x y h;rcases h with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact Or.inr ⟨i,rfl,rfl⟩
    · exact Or.inl ⟨i,rfl,rfl⟩
  · intro x y h;rcases h with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact edge _
    · exact G.symm (edge _)
  · intro x y z hy hz
    rcases hy with ⟨i,xi,rfl⟩|⟨i,xi,rfl⟩ <;> rcases hz with ⟨j,xj,rfl⟩|⟨j,xj,rfl⟩
    · exact congrArg r (li (xi.symm.trans xj))
    · exact (sep i j (xi.symm.trans xj)).elim
    · exact (sep j i (xj.symm.trans xi)).elim
    · exact congrArg l (ri (xi.symm.trans xj))
end London
