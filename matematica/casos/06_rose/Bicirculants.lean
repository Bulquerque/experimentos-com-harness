import Std

/- Positive half of the prime-power bicirculant classification. All statements
are about ordinary labels 1,...,2n and *actual* simple adjacency. The table
of four neighbors in Magic is required to be exact and duplicate-free. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Bicirculants

abbrev V (n : Nat) := Fin n × Bool
abbrev Adj (A : Type) := A → A → Prop
def Simple {A : Type} (g : Adj A) := (∀ a, ¬g a a) ∧ ∀ a b, g a b ↔ g b a
def Inj {A B : Type} (f : A → B) := ∀ a b, f a = f b → a=b

structure Iso {A B : Type} (g : Adj A) (h : Adj B) where
  toF : A → B
  fromF : B → A
  left : ∀ a, fromF (toF a) = a
  right : ∀ b, toF (fromF b) = b
  edge : ∀ a b, g a b ↔ h (toF a) (toF b)

structure Neighbors {A : Type} (g : Adj A) (v a b c d : A) : Prop where
  ab : a≠b
  ac : a≠c
  ad : a≠d
  bc : b≠c
  bd : b≠d
  cd : c≠d
  exactAt : ∀ y, g v y ↔ y=a ∨ y=b ∨ y=c ∨ y=d

def Tetravalent {A : Type} (g : Adj A) :=
  ∀ v, ∃ a b c d, Neighbors g v a b c d

def DMLabel {A : Type} (n : Nat) (g : Adj A) (f : A → Nat) (k : Nat) :=
  (∀ v, 1 ≤ f v ∧ f v ≤ 2*n) ∧ Inj f ∧
  (∀ x, 1 ≤ x → x ≤ 2*n → ∃ v, f v=x) ∧
  (∀ v, ∃ a b c d, Neighbors g v a b c d ∧ f a + f b + f c + f d = k)
def DistanceMagic {A : Type} (n : Nat) (g : Adj A) :=
  ∃ k f, DMLabel n g f k
def SelfReverse {A : Type} (n : Nat) (g : Adj A) :=
  ∃ k f, DMLabel n g f k ∧ ∃ (s : Iso g g), ∀ v, f v + f (s.toF v) = 2*n+1

def prev {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val=0 then ⟨n-1, by have:=i.isLt; omega⟩ else ⟨i.val-1, by have:=i.isLt;omega⟩
def next {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,by have:=i.isLt;omega⟩

theorem prev_val {n} (i : Fin n) : (prev i).val = if i.val=0 then n-1 else i.val-1 := by
  unfold prev; split <;> simp_all
theorem next_val {n} (i : Fin n) : (next i).val = if i.val+1<n then i.val+1 else 0 := by
  unfold next; split <;> simp_all
theorem prev_next {n : Nat} (i : Fin n) : prev (next i) = i := by
  apply Fin.ext;rw [prev_val,next_val];have h:=i.isLt
  by_cases h1 : i.val+1<n
  · simp [h1]
  · simp [h1];omega
theorem next_prev {n : Nat} (i : Fin n) : next (prev i) = i := by
  apply Fin.ext;rw [next_val,prev_val];have h:=i.isLt
  by_cases h1 : i.val=0
  · rw [if_pos h1,h1,if_neg (by omega)]
  · simp only [if_neg h1];split <;> omega
theorem prev_not_next {n : Nat} (hn : n≥3) (i : Fin n) : prev i ≠ next i := by
  intro h; have e:=congrArg Fin.val h; have:=i.isLt
  simp only [prev,next] at e; split at e <;> split at e <;> simp_all <;> omega
theorem prev_ne {n : Nat} (hn : n≥3) (i : Fin n) : prev i ≠ i := by
  intro h; have e:=congrArg Fin.val h; simp only [prev] at e; split at e <;> simp_all <;> omega
theorem next_ne {n : Nat} (hn : n≥3) (i : Fin n) : next i ≠ i := by
  intro h; have e:=congrArg Fin.val h; have:=i.isLt; simp only [next] at e; split at e <;> simp_all <;> omega

def W (n : Nat) (x y : V n) : Prop := y.1 = prev x.1 ∨ y.1 = next x.1

theorem wreath_simple {n : Nat} (hn : n≥3) : Simple (W n) := by
  refine ⟨?_,?_⟩
  · intro x h; cases h with
    | inl e => exact prev_ne hn _ e.symm
    | inr e => exact next_ne hn _ e.symm
  · suffices symm : ∀ a b, W n a b → W n b a by exact fun a b => ⟨symm a b,symm b a⟩
    intro a b h; cases h with
    | inl e => exact Or.inr (by rw [e,next_prev])
    | inr e => exact Or.inl (by rw [e,prev_next])

theorem wreath_neighbors {n : Nat} (hn : n≥3) (v : V n) :
    Neighbors (W n) v (prev v.1,false) (prev v.1,true) (next v.1,false) (next v.1,true) := by
  have e:=prev_not_next hn v.1
  constructor
  · simp
  · exact fun h=>e (congrArg Prod.fst h)
  · exact fun h=>e (congrArg Prod.fst h)
  · exact fun h=>e (congrArg Prod.fst h)
  · exact fun h=>e (congrArg Prod.fst h)
  · simp
  · intro y; obtain ⟨j,b⟩:=y; cases b <;> simp [W]

theorem wreath_tetravalent {n : Nat} (hn : n≥3) : Tetravalent (W n) :=
  fun v => ⟨_,_,_,_,wreath_neighbors hn v⟩

def lab {n : Nat} (v : V n) : Nat := if v.2 then 2*n-v.1.val else v.1.val+1
theorem label_pair {n : Nat} (i : Fin n) : lab (i,false)+lab (i,true)=2*n+1 := by
  have:=i.isLt; simp [lab]; omega

theorem wreath_label {n : Nat} (hn : n≥3) : DMLabel n (W n) lab (4*n+2) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨i,b⟩; have:=i.isLt; cases b <;> simp [lab] <;> omega
  · rintro ⟨i,s⟩ ⟨j,t⟩ h; have:=i.isLt; have:=j.isLt
    cases s <;> cases t <;> simp [lab] at h ⊢ <;> try omega
    all_goals apply Fin.ext; omega
  · intro x hx hx'; by_cases h : x ≤ n
    · exact ⟨(⟨x-1,by omega⟩,false), by simp [lab];omega⟩
    · exact ⟨(⟨2*n-x,by omega⟩,true), by simp [lab];omega⟩
  · intro v; refine ⟨_,_,_,_,wreath_neighbors hn v,?_⟩
    have a:=label_pair (prev v.1);have b:=label_pair (next v.1);omega

def flip (n : Nat) : Iso (W n) (W n) where
  toF := fun v => (v.1,!v.2)
  fromF := fun v => (v.1,!v.2)
  left := by rintro ⟨i,s⟩;cases s <;> rfl
  right := by rintro ⟨i,s⟩;cases s <;> rfl
  edge := by intro a b; rfl

theorem wreath_self_reverse {n : Nat} (hn : n≥3) : SelfReverse n (W n) := by
  refine ⟨_,_,wreath_label hn,flip n,?_⟩
  rintro ⟨i,b⟩; have h:=label_pair i; cases b <;> simp [flip] <;> omega

theorem Iso.pullLabel {A B : Type} {g : Adj A} {h : Adj B} {n k : Nat}
    (I : Iso g h) {f : B → Nat} (hf : DMLabel n h f k) : DMLabel n g (fun a => f (I.toF a)) k := by
  obtain ⟨hr,hi,hs,hn⟩ := hf
  have fi : Inj I.fromF := by
    intro x y e; have h:=congrArg I.toF e; simpa [I.right] using h
  have ti : Inj I.toF := by
    intro x y e; have h:=congrArg I.fromF e; simpa [I.left] using h
  refine ⟨fun x=>hr _,fun a b e=>ti a b (hi _ _ e),?_,?_⟩
  · intro m hm hm'; obtain ⟨v,hv⟩:=hs m hm hm'
    exact ⟨I.fromF v,by simpa [I.right] using hv⟩
  · intro v;obtain ⟨a,b,c,d,hN,hS⟩:=hn (I.toF v)
    refine ⟨I.fromF a,I.fromF b,I.fromF c,I.fromF d,?_,by simpa [I.right] using hS⟩
    constructor
    · exact fun e=>hN.ab (fi _ _ e)
    · exact fun e=>hN.ac (fi _ _ e)
    · exact fun e=>hN.ad (fi _ _ e)
    · exact fun e=>hN.bc (fi _ _ e)
    · exact fun e=>hN.bd (fi _ _ e)
    · exact fun e=>hN.cd (fi _ _ e)
    · intro y;rw [I.edge,hN.exactAt];constructor
      · intro e;rcases e with e|e|e|e
        all_goals first | left; simpa [I.left] using congrArg I.fromF e | right;left; simpa [I.left] using congrArg I.fromF e | right;right;left;simpa [I.left] using congrArg I.fromF e | right;right;right;simpa [I.left] using congrArg I.fromF e
      · intro e;rcases e with e|e|e|e
        all_goals first | left;simpa [e,I.right] | right;left;simpa [e,I.right] | right;right;left;simpa [e,I.right] | right;right;right;simpa [e,I.right]

theorem wreath_implies_magic {A : Type} {g : Adj A} {n : Nat} (hn : n≥3) (I : Iso g (W n)) :
    DistanceMagic n g := ⟨_,_,I.pullLabel (wreath_label hn)⟩

#print axioms wreath_simple
#print axioms wreath_tetravalent
#print axioms wreath_self_reverse
#print axioms wreath_implies_magic
end Bicirculants
