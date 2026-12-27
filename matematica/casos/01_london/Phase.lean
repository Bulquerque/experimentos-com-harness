import Split
set_option autoImplicit false
namespace London
def modelMap {P I J A B : Type} (f : I→J) (g : A→B)
    (fi : ∀ {x y}, f x=f y → x=y) (gi : ∀ {x y},g x=g y → x=y) :
    Emb (model P I A) (model P J B) where
  f := fun x => match x with
    | .inl (p,i) => .inl (p,f i) | .inr a => .inr (g a)
  inj := by
    intro x y eq;rcases x with ⟨p,i⟩|a <;> rcases y with ⟨q,j⟩|b
    · simp at eq ⊢;exact ⟨eq.1,fi eq.2⟩
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (gi (Sum.inr.inj eq))
  edge := by intro x y h;rcases x with ⟨_,_⟩|_ <;> rcases y with ⟨_,_⟩|_ <;> exact h

theorem can_map (P Q : Goal) (n : Nat) (f : ∀ {V} (G : Graph V), P G → Q G)
    {V} (G : Graph V) (h : Can P n G) : Can Q n G := by
  simpa using can_seq P Q n 0 (fun g p => f g p) G h

def twoIdx (m : Nat) (x : Bool×Fin m) : Fin (2*m) :=
  ⟨if x.1 then m+x.2.val else x.2.val,by have:=x.2.isLt;split <;> omega⟩
theorem two_inj (m : Nat) {a b : Bool×Fin m} (e : twoIdx m a=twoIdx m b) : a=b := by
  have h:=congrArg Fin.val e
  rcases a with ⟨a,i⟩;rcases b with ⟨b,j⟩
  have hi := i.isLt;have hj := j.isLt
  cases a <;> cases b <;> simp [twoIdx] at h ⊢ <;> first | apply Fin.ext;omega | omega

def view {n : Nat} (p : Fin (n+1)) : Option (Fin n) :=
  if h : p.val=n then none else some ⟨p.val,by have := p.isLt;omega⟩
theorem view_inj {n : Nat} {x y : Fin (n+1)} (e : view x=view y) : x=y := by
  unfold view at e;split at e <;> split at e <;> simp_all [Fin.ext_iff]

def rot {r : Nat} (p : Fin r) : Fin r :=
  ⟨if p.val+1<r then p.val+1 else 0,by have:=p.isLt;split <;> omega⟩
def back {r : Nat} (p : Fin r) : Fin r :=
  ⟨if p.val=0 then r-1 else p.val-1,by have:=p.isLt;split <;> omega⟩
theorem rot_prop {r : Nat} (hr : 2≤r) (p : Fin r) :
    p≠rot p ∧ back (rot p)=p ∧ rot (back p)=p := by
  have hp:=p.isLt
  simp [Fin.ext_iff,rot,back]
  constructor
  · split <;> omega
  constructor
  · by_cases h : p.val+1<r
    · have h' : ¬ r≤p.val+1 := by omega
      simp [h,h']
    · have h' : r≤p.val+1 := by omega
      simp [h'];omega
  · by_cases h : p.val=0
    · have q : ¬r-1+1<r := by omega
      simp [h,q]
    · have q : p.val-1+1<r := by omega
      simp [h,q];omega

theorem numeric_step {V : Type} (G : Graph V) (r m t : Nat) (hr : 2≤r)
    (e : Emb (model (Fin r) (Fin (2*m)) (Fin t)) G) :
    Can (Has (model (Fin r) (Fin m) (Fin (t+1)))) 1 G := by
  have h := split_step ((modelMap (P:=Fin r) (twoIdx m) id (two_inj m) (fun e => e)).trans e)
    rot back (fun p => (rot_prop hr p).1) (fun p => (rot_prop hr p).2.1) (fun p => (rot_prop hr p).2.2)
  apply can_map _ _ _ _ G h
  intro U g hh; obtain ⟨ee⟩ := hh
  exact ⟨(modelMap id view (fun e=>e) view_inj).trans ee⟩

def need (m : Nat) : Nat→Nat | 0 => m | n+1 => 2*need m n
theorem fill (r m n t : Nat) (hr : 2≤r) {V : Type} (G : Graph V)
    (e : Emb (model (Fin r) (Fin (need m n)) (Fin t)) G) :
    Can (Has (model (Fin r) (Fin m) (Fin (t+n)))) n G := by
  induction n generalizing V t with
  | zero => exact ⟨e⟩
  | succ n ih =>
    have h := numeric_step G r (need m n) t hr e
    apply can_seq _ _ 1 n _ G h
    intro U g hh;obtain ⟨ee⟩ := hh
    have ih' := ih (t+1) g ee
    have eq : t+1+n = t+(n+1) := by omega
    rwa [eq] at ih'
def baseEmb (P I : Type) : Emb (model P I (Fin 0)) (partite P I) where
  f := fun x => match x with | .inl z => z | .inr a => Fin.elim0 a
  inj := by
    intro x y e;rcases x with x|a <;> rcases y with y|b
    · exact congrArg Sum.inl e
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0
  edge := by
    intro x y e;rcases x with x|a <;> rcases y with y|b
    · exact e
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0

def promote {r m : Nat} : Emb (partite (Fin (r+1)) (Fin m)) (model (Fin r) (Fin m) (Fin m)) where
  f := fun (p,i) => match view p with | none => .inr i | some q => .inl (q,i)
  inj := by
    intro ⟨p,i⟩ ⟨q,j⟩ e
    cases h : view p <;> cases k : view q <;> simp [h,k] at e
    · exact Prod.ext (view_inj (h.trans k.symm)) e
    · exact Prod.ext (view_inj (h.trans ((congrArg some e.1).trans k.symm))) e.2
  edge := by
    intro ⟨p,i⟩ ⟨q,j⟩ ne
    change p≠q at ne
    cases h : view p <;> cases k : view q <;> simp only [h,k]
    · exact (ne (view_inj (h.trans k.symm))).elim
    · trivial
    · trivial
    · exact fun eq => ne (view_inj (h.trans ((congrArg some eq).trans k.symm)))

theorem add_class {V : Type} (G : Graph V) (r m : Nat) (hr : 2≤r)
    (e : Emb (partite (Fin r) (Fin (need m m))) G) :
    Can (Has (partite (Fin (r+1)) (Fin m))) m G := by
  have h:=fill r m m 0 hr G ((baseEmb _ _).trans e)
  simp only [Nat.zero_add] at h
  apply can_map _ _ _ _ G h
  intro U g hh; obtain ⟨ee⟩ := hh
  have ee' : Emb (model (Fin r) (Fin m) (Fin (0+m))) g := ee
  rw [Nat.zero_add] at ee'
  exact ⟨promote.trans ee'⟩
#print axioms add_class
end London
