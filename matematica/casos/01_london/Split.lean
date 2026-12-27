import Game
set_option autoImplicit false
set_option linter.unnecessarySimpa false
namespace London
variable {P I A V : Type} {G : Graph V}
abbrev Role (P I A : Type) := Sum (P × I) A
def tagRole (b : Bool) : Role P I (Option A) → Option (Role P (Bool×I) A)
| .inl (p,i) => some (.inl (p,b,i))
| .inr none => none
| .inr (some a) => some (.inr a)
theorem tagRole_inj (b : Bool) {x y : Role P I (Option A)} (eq : tagRole b x=tagRole b y) : x=y := by
  rcases x with ⟨p,i⟩|a <;> rcases y with ⟨q,j⟩|a'
  · simpa [tagRole] using eq
  · cases a' <;> simp [tagRole] at eq
  · cases a <;> simp [tagRole] at eq
  · cases a <;> cases a' <;> simp_all [tagRole]

theorem split_step (e : Emb (model P (Bool×I) A) G)
    (rot inv : P→P) (nfix : ∀p, p≠rot p)
    (ir : ∀ p,inv (rot p)=p) (ri : ∀p,rot (inv p)=p) :
    Can (Has (model P I (Option A))) 1 G := by
  let l (z : P×I) := e.f (.inl (z.1,false,z.2))
  let r (z : P×I) := e.f (.inl (rot z.1,true,z.2))
  have linj {u v} (h : l u=l v) : u=v := by
    rcases u with ⟨p,i⟩;rcases v with ⟨q,j⟩
    simpa [l] using h
  have rinj {u v} (h : r u=r v) : u=v := by
    rcases u with ⟨p,i⟩;rcases v with ⟨q,j⟩
    have h' : rot p=rot q ∧ i=j := by simpa [r] using h
    have q' := congrArg inv h'.1
    simp only [ir] at q'
    exact Prod.ext q' h'.2
  have sep (u v) : l u ≠ r v := by simp [l,r]
  have edge (z : P×I) : G.adj (l z) (r z) := e.edge (nfix z.1)
  obtain ⟨M,hM⟩ := matching_pairs G l r linj rinj sep edge
  let blue (x : Option V) := ∃ z : P×I,x=some (r z)
  let cut : Cut (Option V) := ⟨fun x y => blue x ∨ blue y,fun x y => or_comm⟩
  refine ⟨M,cut,?_⟩
  intro b
  let F := fun z : Role P I (Option A) => (tagRole b z).map e.f
  have opt_inj {u v : Option (Role P (Bool×I) A)} (h : u.map e.f=v.map e.f) : u=v := by
    cases u <;> cases v <;> simpa using h
  have FI {u v} (h : F u=F v) : u=v := tagRole_inj b (opt_inj h)
  let core (j : Bool) (p : P) (i : I) := e.f (.inl (p,j,i))
  let apex (a : A) := e.f (.inr a)
  have bc (j : Bool) (p : P) (i : I) : blue (some (core j p i)) ↔ j=true := by
    cases j
    · simp [blue,r,core]
    · constructor
      · intro; rfl
      · intro; exact ⟨(inv p,i),by simp [core,r,ri]⟩
  have bt (a : A) : ¬blue (some (apex a)) := by simp [blue,apex,r]
  have bn : ¬blue none := by simp [blue]
  have ic (j : Bool) (p : P) (i : I) : incident M (core j p i) := by
    cases j
    · exact ⟨r (p,i),(hM _ _).mpr (Or.inl ⟨(p,i),rfl,rfl⟩)⟩
    · exact ⟨l (inv p,i),(hM _ _).mpr (Or.inr ⟨(inv p,i),by simp [core,r,ri],rfl⟩)⟩
  have cc (j) (p q : P) (i k : I) : ¬ M.rel (core j p i) (core j q k) := by
    cases j <;> simp [hM,core,l,r]
  have ca (j) (p : P) (i : I) (a : A) : ¬ M.rel (core j p i) (apex a) := by
    simp [hM,core,apex,l,r]
  have selector (x y : Option V) (hx : blue x ↔ b=true) (hy : blue y → b=true) :
      (if b then cut.rel x y else ¬ cut.rel x y) := by
    cases b with
    | false =>
      change ¬(blue x ∨ blue y)
      intro H;rcases H with H|H
      · cases hx.mp H
      · cases hy H
    | true => exact Or.inl (hx.mpr rfl)
  have cc' (p q : P) (i k : I) (ne : p≠q) :
      (side (grow G M) cut b).adj (some (core b p i)) (some (core b q k)) :=
    ⟨⟨e.edge ne,cc _ _ _ _ _⟩,selector _ _ (bc _ _ _) (bc _ _ _).mp⟩
  have ca' (p : P) (i : I) (a : A) :
      (side (grow G M) cut b).adj (some (core b p i)) (some (apex a)) :=
    ⟨⟨e.edge True.intro,ca _ _ _ _⟩,selector _ _ (bc _ _ _) (fun h => (bt _ h).elim)⟩
  have cn' (p : P) (i : I) : (side (grow G M) cut b).adj (some (core b p i)) none :=
    ⟨ic _ _ _,selector _ _ (bc _ _ _) (fun h => (bn h).elim)⟩
  refine ⟨⟨F,@FI,?_⟩⟩
  intro x y h
  rcases x with ⟨p,i⟩|a <;> rcases y with ⟨q,k⟩|a'
  · exact cc' _ _ _ _ h
  · cases a' with
    | none => exact cn' _ _
    | some u => exact ca' _ _ _
  · cases a with
    | none => exact (side _ _ _).symm (cn' _ _)
    | some u => exact (side _ _ _).symm (ca' _ _ _)
  · exact False.elim h
#print axioms split_step
end London
