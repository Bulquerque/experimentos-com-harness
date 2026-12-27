import Area
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
variable {X V : Type}

theorem joinWalk {H : Simple X} {i j : Nat} {a b c : X} (p : Walk H i a b)
    (q : Walk H j b c) : Walk H (j+i) a c := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact Walk.cons e (ih q)
theorem flipWalk {H : Simple X} {n : Nat} {a b : X} (p : Walk H n a b) :
    Walk H n b a := by
  induction p with
  | nil => exact .nil _
  | @cons n a b c e _ ih =>
    have E : Walk H 1 b a := .cons (H.symm e) (.nil _)
    have w := joinWalk ih E
    simpa [Nat.add_comm] using w

def conn (H : Simple X) (x y : X) : Prop := ∃ n, Walk H n x y
theorem conn_refl (H : Simple X) (x : X) : conn H x x := ⟨0,.nil _⟩
theorem conn_symm {H : Simple X} {a b} (p : conn H a b) : conn H b a := by
  obtain ⟨n,w⟩ := p;exact ⟨n,flipWalk w⟩
theorem conn_trans {H : Simple X} {a b c} (p : conn H a b) (q : conn H b c) :
    conn H a c := by
  obtain ⟨i,w⟩ := p;obtain ⟨j,v⟩ := q;exact ⟨_,joinWalk w v⟩
def compRel (H : Simple X) : Setoid X :=
  ⟨conn H,⟨conn_refl H,conn_symm,conn_trans⟩⟩
theorem hasRepr (s : Setoid X) (q : Quotient s) : ∃ x, Quotient.mk s x=q :=
  Quotient.inductionOn q (fun x => ⟨x,rfl⟩)
noncomputable def representative (s : Setoid X) (q : Quotient s) : X := Classical.choose (hasRepr s q)
noncomputable def anchor (H : Simple X) (x : X) : X :=
  representative (compRel H) (Quotient.mk (compRel H) x)
theorem anchor_conn (H : Simple X) (x : X) : conn H (anchor H x) x :=
  Quotient.exact (Classical.choose_spec (hasRepr (compRel H) (Quotient.mk (compRel H) x)))
theorem same_anchor {H : Simple X} {x y} (c : conn H x y) : anchor H x=anchor H y :=
  congrArg (representative (compRel H)) (Quotient.sound (s:=compRel H) c)

theorem inside_walk {H : Simple X} {P : X → Prop}
    (closed : ∀ {a b}, P a → H.adj a b → P b) {n a b} (w : Walk H n a b)
    (pa : P a) : ∃ pb : P b, Walk (induced H P) n ⟨a,pa⟩ ⟨b,pb⟩ := by
  induction w with
  | nil => exact ⟨pa,.nil _⟩
  | @cons k u v z e _ ih =>
    obtain ⟨pc,w⟩ := ih (closed pa e)
    exact ⟨pc,@Walk.cons _ (induced H P) k ⟨u,pa⟩ ⟨v,closed pa e⟩ ⟨z,pc⟩ e w⟩

structure ColoredPatch (H : Simple X) (M : X → Prop) (z : X) where
  P : X → Prop
  home : P z
  closed : ∀ {a b}, P a → H.adj a b → P b
  paint : X → Nat
  range : ∀ a, P a → 1≤paint a ∧ paint a≤4
  apart : ∀ {a b n}, P a → a≠b → paint a=paint b → Walk H n a b → paint a<n
  marked : ∀ a, P a → M a → paint a=1

theorem ColoredPatch.contains {H : Simple X} {M : X → Prop} {z v}
    (p : ColoredPatch H M z) (w : conn H z v) : p.P v := by
  obtain ⟨n,k⟩ := w
  exact (inside_walk p.closed k p.home).choose

theorem glue_patches {H : Simple X} (M : X → Prop)
    (locality : ∀ z, Nonempty (ColoredPatch H M z)) :
    ∃ c, Packing H c ∧ ∀ v, M v → c v=1 := by
  let pts := fun z => Classical.choice (locality z)
  let c := fun x => (pts (anchor H x)).paint x
  have valid (x : X) : (pts (anchor H x)).P x := (pts _).contains (anchor_conn H x)
  refine ⟨c,⟨fun x => (pts _).range _ (valid x),?_⟩,fun v mv => (pts _).marked _ (valid v) mv⟩
  intro a b n ne ec w
  have e := same_anchor (H:=H) (⟨n,w⟩ : conn H a b)
  change (pts (anchor H a)).paint a = (pts (anchor H b)).paint b at ec
  rw [←e] at ec
  exact (pts (anchor H a)).apart (valid a) ne ec w

variable {G : Simple V}
def isAxisMarked (G : Simple V) : CapVertex G → Prop
  | .inl q => Mark (trimmed G) q
  | .inr _ => False

theorem glue_original (deg : Subcubic G) (sat : ZeroSat G) (short : ShortAtBranches G)
    (F : FiniteIndex V)
    (locals : ∀ (z : Atom G) (n : Nat) (p : Line (Axis G) n), Maximal p z →
      ∃ c, Packing (localDec G p) c ∧
        ∀ q (h : p.Has q), Mark (trimmed G) q → c ⟨.inl q,h⟩=1) :
    ∃ c, Packing G c := by
  apply Exists.elim (glue_patches (isAxisMarked G) ?_)
  · intro c h
    exact ⟨_,restore_all deg sat h.1 (fun q m => h.2 (.inl q) m)⟩
  · intro v
    let z := rootOf v
    obtain ⟨n,p,maxp⟩ := has_maximal (Axis G) (finite_quot_core G F) z
    obtain ⟨c,hc,marks⟩ := locals z n p maxp
    let P := fun a : CapVertex G => p.Has (rootOf a)
    let color : CapVertex G → Nat := fun a => if h : P a then c ⟨a,h⟩ else 1
    have closed : ∀ {a b}, P a → (decorated G).adj a b → P b := by
      intro a b ha e
      rcases root_adj_or_equal e with h|h
      · exact line_closed (reduced_degree_at_most_two G deg sat short) maxp ha h
      · change p.Has (rootOf b); rw [←h]; exact ha
    refine ⟨⟨P,maxp.contains,closed,color,?_,?_,?_⟩⟩
    · intro a ha
      simpa [color,ha] using hc.1 ⟨a,ha⟩
    · intro a b k ha ne eq w
      obtain ⟨hb,r⟩ := inside_walk closed w ha
      have ce : c ⟨a,ha⟩=c ⟨b,hb⟩ := by simpa [color,ha,hb] using eq
      have val := hc.2 (u:=⟨a,ha⟩) (v:=⟨b,hb⟩) (fun x => ne (congrArg Subtype.val x)) ce r
      simpa [color,ha] using val
    · intro a ha m
      cases a with
      | inr _ => exact False.elim m
      | inl q => simpa [color,ha] using marks q ha m
#print axioms glue_original
end Packing.Graph
