import Presentation
set_option autoImplicit false
open Bicirculants Finset
namespace BiGraph
namespace Orbit
variable {n : ℕ} [NeZero n] {X Y : Type}
def pull (f : P n ≃ X) (g : Adj X) : Adj (P n) := fun x y => g (f x) (f y)
def ShiftOne (h : Adj (P n)) : Prop :=
  ∀ (x y : P n), h x y ↔ h (x.1+1,x.2) (y.1+1,y.2)

/-- The powers of the single simultaneous successor give every translation.
No arbitrary difference-set/offset representation is assumed. -/
theorem translate {h : Adj (P n)} (one : ShiftOne h) (k i j : ZMod n) (t s : Bool) :
    h (i+k,t) (j+k,s) ↔ h (i,t) (j,s) := by
  have H (m : ℕ) : h (i+(m:ZMod n),t) (j+(m:ZMod n),s) ↔ h (i,t) (j,s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e := (one (i+(m:ZMod n),t) (j+(m:ZMod n),s)).symm.trans ih
      simpa [Nat.cast_succ,add_assoc] using e
  simpa only [ZMod.natCast_zmod_val] using H k.val

def rawIso (f : P n ≃ X) (g : Adj X) : Iso g (pull f g) where
  toF := f.symm
  fromF := f
  left := f.apply_symm_apply
  right := f.symm_apply_apply
  edge := by intro x y;simp [pull]

theorem transferConnected {g : Adj X} {h : Adj Y} (iso : Iso g h) (c : Connected g) : Connected h := by
  have mapw (u v : X) (w : Reach g u v) : Reach h (iso.toF u) (iso.toF v) := by
    induction w with
    | nil => exact .nil
    | step _ e ih => exact .step ih ((iso.edge _ _).mp e)
  intro x y
  have w := mapw _ _ (c (iso.fromF x) (iso.fromF y))
  simpa only [iso.right] using w

theorem transferTetra {g:Adj X} {h:Adj Y} (iso:Iso g h) (T : Tetravalent g) : Tetravalent h := by
  have inj : Function.Injective iso.toF := fun x y eq => (iso.left x).symm.trans ((congrArg iso.fromF eq).trans (iso.left y))
  intro y
  obtain ⟨a,b,c,d,N⟩ := T (iso.fromF y)
  refine ⟨iso.toF a,iso.toF b,iso.toF c,iso.toF d,
    fun e=>N.ab (inj e),fun e=>N.ac (inj e),fun e=>N.ad (inj e),
    fun e=>N.bc (inj e),fun e=>N.bd (inj e),fun e=>N.cd (inj e),?_⟩
  intro z
  have h' := (iso.edge (iso.fromF y) (iso.fromF z)).symm.trans (N.exactAt (iso.fromF z))
  simp only [iso.right] at h'
  rw [h']
  constructor
  · rintro (e|e|e|e) <;> first | exact Or.inl ((iso.right z).symm.trans (congrArg iso.toF e)) | exact Or.inr (Or.inl ((iso.right z).symm.trans (congrArg iso.toF e))) | exact Or.inr (Or.inr (Or.inl ((iso.right z).symm.trans (congrArg iso.toF e)))) | exact Or.inr (Or.inr (Or.inr ((iso.right z).symm.trans (congrArg iso.toF e))))
  · rintro (e|e|e|e) <;> subst z <;> simp only [iso.left] <;> simp

theorem transferSimple {g:Adj X} {h:Adj Y} (iso:Iso g h) (sg:Simple g) : Simple h := by
  constructor
  · intro y e;apply sg.1 (iso.fromF y);apply (iso.edge _ _).mpr;simpa [iso.right]
  · intro x y
    have E := (iso.edge (iso.fromF x) (iso.fromF y)).symm.trans ((sg.2 _ _).trans (iso.edge _ _))
    simpa only [iso.right] using E

theorem cross {h: Adj (P n)} (c:Connected h) : ∃ i j : ZMod n, h (i,false) (j,true) := by
  by_contra! no
  have color {y:P n} (w : Reach h (0,false) y) : y.2=false := by
    induction w with
    | nil => rfl
    | @step y z _ e ih =>
      rcases y with ⟨i,a⟩; rcases z with ⟨j,b⟩
      cases a <;> cases b <;> first | rfl | contradiction | exact (no i j e).elim
  exact Bool.noConfusion (color (c _ (0,true)))

def reset (a b : ZMod n) : P n ≃ P n where
  toFun x := (x.1+(if x.2 then b else a),x.2)
  invFun x := (x.1-(if x.2 then b else a),x.2)
  left_inv := by rintro ⟨i,t⟩;simp
  right_inv := by rintro ⟨i,t⟩;simp

theorem reset_preserves {h:Adj (P n)} (one : ShiftOne h) (a b : ZMod n) :
    ShiftOne (pull (reset a b) h) := by
  intro x y;rcases x with ⟨i,t⟩;rcases y with ⟨j,s⟩
  have H := one (reset a b (i,t)) (reset a b (j,s))
  simpa [pull,reset,add_right_comm] using H

noncomputable def offsets (h : Adj (P n)) (a b : Bool) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter (fun k => h (k,a) (0,b))
theorem offset_spec (h : Adj (P n)) (a b : Bool) (k : ZMod n) :
    k∈offsets h a b ↔ h (k,a) (0,b) := by
  classical
  simp [offsets]
theorem diff {h:Adj (P n)} (one:ShiftOne h) (i j:ZMod n) (t s:Bool) :
    h (i,t) (j,s) ↔ i-j∈offsets h t s := by
  rw [offset_spec]
  simpa only [sub_eq_add_neg,add_neg_cancel] using (translate one (-j) i j t s).symm

theorem table_eq {h:Adj (P n)} (one:ShiftOne h) (sg:Simple h) :
    h=Tab (offsets h false false) (offsets h true true) (offsets h false true) := by
  funext x y;apply propext
  rcases x with ⟨i,t⟩;rcases y with ⟨j,s⟩;cases t <;> cases s
  · exact diff one _ _ _ _
  · exact diff one _ _ _ _
  · exact (sg.2 _ _).trans (diff one _ _ _ _)
  · exact diff one _ _ _ _

theorem internal_props {h:Adj (P n)} (one:ShiftOne h) (sg:Simple h) (b:Bool) :
    0∉offsets h b b ∧ negClosed (offsets h b b) := by
  constructor
  · simpa [offset_spec] using sg.1 (0,b)
  · intro v hv
    have E := (sg.2 _ _).mp ((offset_spec _ _ _ _).mp hv)
    simpa only [zero_sub] using (diff one 0 v b b).mp E

def layerEmb (b neg : Bool) : ZMod n ↪ P n where
  toFun x := (if neg then -x else x,b)
  inj' := by intro i j e;have E:=congrArg Prod.fst e;cases neg <;> simpa using E

theorem union_count (b1 b2 t1 t2 : Bool) (different : b1≠b2)
    (A B : Finset (ZMod n)) :
    ((A.map (layerEmb b1 t1)) ∪ (B.map (layerEmb b2 t2))).card=A.card+B.card := by
  rw [card_union_of_disjoint,card_map,card_map]
  apply Finset.disjoint_left.mpr
  intro p pa pb
  obtain ⟨u,_,rfl⟩ := mem_map.mp pa
  obtain ⟨v,_,E⟩ := mem_map.mp pb
  exact different (congrArg Prod.snd E.symm)

theorem exactFour {h:Adj (P n)} (t:Tetravalent h) (x : P n) (F : Finset (P n))
    (mem : ∀ y, y∈F ↔ h x y) : F.card=4 := by
  classical
  obtain ⟨a,b,c,d,N⟩:=t x
  have eq : F={a,b,c,d} := by
    ext y;simp only [mem_insert,mem_singleton];exact (mem y).trans (N.exactAt y)
  simp [eq,N.ab,N.ac,N.ad,N.bc,N.bd,N.cd]

theorem mem_layer (A : Finset (ZMod n)) (t b : Bool) (k : ZMod n) (s : Bool) :
    (k,s)∈ A.map (layerEmb t b) ↔ s=t ∧ (if b then -k else k)∈A := by
  constructor
  · intro m
    obtain ⟨v,hv,e⟩ := mem_map.mp m
    have side := congrArg Prod.snd e
    have x := congrArg Prod.fst e
    refine ⟨side.symm,?_⟩
    cases b
    · change v=k at x; simpa only [←x] using hv
    · change -v=k at x;simpa only [←x,neg_neg] using hv
  · rintro ⟨rfl,h⟩
    exact mem_map.mpr ⟨(if b then -k else k),h,by cases b <;> simp [layerEmb]⟩

theorem valencies (A B S : Finset (ZMod n)) (T:Tetravalent (Tab A B S)) :
    A.card+S.card=4 ∧ B.card+S.card=4 := by
  constructor
  · let F := A.map (layerEmb false true) ∪ S.map (layerEmb true true)
    have E := exactFour T (0,false) F (by
      rintro ⟨k,b⟩;cases b <;> simp only [F,Finset.mem_union,mem_layer] <;> simp [Tab])
    simpa only [F,union_count false true true true (by decide)] using E
  · let F := B.map (layerEmb true true) ∪ S.map (layerEmb false false)
    have E := exactFour T (0,true) F (by
      rintro ⟨k,b⟩;cases b <;> simp only [F,Finset.mem_union,mem_layer] <;> simp [Tab])
    simpa only [F,union_count true false true false (by decide)] using E
end Orbit

def OrbitChart {X : Type} (g: Adj X) (n:ℕ) : Prop :=
  ∃ f : P n ≃ X, Orbit.ShiftOne (Orbit.pull f g)

theorem orbit_presentation {X:Type} {g:Adj X} {n:ℕ} [NeZero n]
    (chart : OrbitChart g n) (sg:Simple g) (cg:Connected g) (dg:Tetravalent g) :
    ∃ A B S : Finset (ZMod n), Nonempty (Iso g (Tab A B S)) ∧
    0∈S ∧ 0∉A ∧ 0∉B ∧ negClosed A ∧ negClosed B ∧
    A.card+S.card=4 ∧ B.card+S.card=4 := by
  obtain ⟨f,one⟩:=chart
  let h:=Orbit.pull f g
  let I:=Orbit.rawIso f g
  obtain ⟨a,b,ab⟩:=Orbit.cross (Orbit.transferConnected I cg)
  let J:=Orbit.rawIso (Orbit.reset a b) h
  let h':=Orbit.pull (Orbit.reset a b) h
  let K:=compIso I J
  have s':Simple h':=Orbit.transferSimple K sg
  have one':Orbit.ShiftOne h':=Orbit.reset_preserves one a b
  have E:=Orbit.table_eq one' s'
  let A:=Orbit.offsets h' false false
  let B:=Orbit.offsets h' true true
  let S:=Orbit.offsets h' false true
  have E' : h'=Tab A B S:=E
  have I' : Nonempty (Iso g (Tab A B S)) := E' ▸ (⟨K⟩ : Nonempty (Iso g h'))
  have zero : (0:ZMod n)∈S := by
    apply (Orbit.offset_spec ..).mpr;simpa [h',h,Orbit.pull,Orbit.reset] using ab
  obtain ⟨a0,ac⟩:=Orbit.internal_props one' s' false
  obtain ⟨b0,bc⟩:=Orbit.internal_props one' s' true
  have tet:Tetravalent (Tab A B S) := E' ▸ Orbit.transferTetra K dg
  obtain ⟨v,w⟩:=Orbit.valencies A B S tet
  exact ⟨A,B,S,I',zero,a0,b0,ac,bc,v,w⟩
#print axioms orbit_presentation
end BiGraph

