import Triangle
set_option autoImplicit false
namespace Supertokens
def triGoal : State := ⟨1,1,0,0⟩
theorem tri_stall {u : State} (e : Step 1 start u) : L 1 u triGoal=4 := by
  cases e with
  | move t v hx hy he =>
    cases t <;> simp only [put,get,start,triGoal] at *
    all_goals
      have hv : v=2 := by simp [Good,InBounds,Adj] at hy he; omega
      subst v; decide
theorem tri_lower {k : Nat} (w : Walk 1 k start triGoal) : 5≤k := by
  generalize hs : start=s at w
  generalize ht : triGoal=t at w
  cases w with
  | nil => exact False.elim ((by decide : start≠triGoal) (hs.trans ht.symm))
  | cons e w =>
    subst s; subst t
    have h₁ := tri_stall e
    have h₂ := walk_bound w (by decide : Good 1 triGoal)
    rw [L_self] at h₂; omega

theorem triangle_exact : DiameterSpec 1 5 := by
  have hs : Good 1 start := by decide
  have ht : Good 1 triGoal := by decide
  obtain ⟨k,hk,b⟩ := Triangle.upper start triGoal hs ht
  have lb := tri_lower hk
  have eq : k=5 := by omega
  exact ⟨Triangle.upper,⟨start,triGoal,hs,ht,eq ▸ hk,fun _ w => tri_lower w⟩⟩

theorem diameter_odd_four_capacity_two (m : Nat) (hm : 1≤m) : DiameterSpec m (4*m+1) := by
  by_cases small : m=1
  · subst m; exact triangle_exact
  · exact diameter_odd_ge5 m (by omega)

-- Separate check of the definition of legal vertices against literal counts.
def occ (x : State) (z : Int) : Nat :=
  (if x.a=z then 1 else 0) + (if x.b=z then 1 else 0) +
  (if x.c=z then 1 else 0) + (if x.d=z then 1 else 0)
def Legal (m : Nat) (x : State) : Prop :=
  (∀ i, InBounds m (get x i)) ∧ (∀ z, occ x z≤2)
theorem good_iff_legal (m : Nat) (x : State) : Good m x ↔ Legal m x := by
  constructor
  · intro h; refine ⟨bound_get h,?_⟩
    intro z; unfold Good at h
    by_cases a : x.a=z <;> by_cases b : x.b=z <;> by_cases c : x.c=z <;> by_cases d : x.d=z <;>
      simp [occ,a,b,c,d] <;> omega
  · intro h
    obtain ⟨hb,hc⟩ := h
    refine ⟨hb .A,hb .B,hb .C,hb .D,?_,?_,?_,?_⟩
    · rintro ⟨e,f⟩; have h := hc x.c; simp [occ,e,f] at h <;> omega
    · rintro ⟨e,f⟩; have h := hc x.d; simp [occ,e,f] at h <;> omega
    · rintro ⟨e,f⟩; have h := hc x.d; simp [occ,e,f] at h <;> omega
    · rintro ⟨e,f⟩; have h := hc x.d; simp [occ,e,f] at h <;> omega

-- Paper relation: one named token moves to a neighbour, all others stand.
def PaperEdge (m : Nat) (x y : State) : Prop :=
  Legal m x ∧ Legal m y ∧ ∃ t : Token, Adj m (get x t) (get y t) ∧
    get x t ≠ get y t ∧ ∀ i, i≠t → get x i=get y i
theorem unchanged (x : State) (t i : Token) (v : Int) (ne : i≠t) :
    get x i = get (put x t v) i := by cases i <;> cases t <;> first | rfl | exact False.elim (ne rfl)
theorem restore {x y : State} (t : Token) (he : ∀ i, i≠t → get x i=get y i) :
    put x t (get y t)=y := by
  cases x with | mk a b c d =>
    cases y with | mk A B C D =>
      cases t <;> simp only [put,get]
      all_goals
        first
        | have h₁ := he .B (by decide); have h₂ := he .C (by decide); have h₃ := he .D (by decide); simp only [get] at *; simp_all
        | have h₁ := he .A (by decide); have h₂ := he .C (by decide); have h₃ := he .D (by decide); simp only [get] at *; simp_all
        | have h₁ := he .A (by decide); have h₂ := he .B (by decide); have h₃ := he .D (by decide); simp only [get] at *; simp_all
        | have h₁ := he .A (by decide); have h₂ := he .B (by decide); have h₃ := he .C (by decide); simp only [get] at *; simp_all

theorem step_iff_paper {m : Nat} (hm : 1≤m) (x y : State) : Step m x y ↔ PaperEdge m x y := by
  constructor
  · intro step; cases step with
    | move t v hx hy he =>
      refine ⟨(good_iff_legal _ _).mp hx,(good_iff_legal _ _).mp hy,t,by simpa using he,?_,?_⟩
      · simp only [get_put]; intro eq; rw [←eq] at he; exact no_loop hm he
      · intro i ne; exact unchanged x t i v ne
  · rintro ⟨hx,hy,t,adj,_,other⟩
    have eq := restore t other
    have h := Step.move x t (get y t) ((good_iff_legal _ _).mpr hx)
      (by rw [eq]; exact (good_iff_legal _ _).mpr hy) adj
    simpa only [eq] using h

inductive PaperWalk (m : Nat) : Nat → State → State → Prop where
  | nil (x : State) : PaperWalk m 0 x x
  | cons {x y z : State} {k : Nat} : PaperEdge m x y → PaperWalk m k y z → PaperWalk m (k+1) x z
theorem walks_iff {m k : Nat} (hm : 1≤m) (x y : State) :
    Walk m k x y ↔ PaperWalk m k x y := by
  constructor
  · intro w; induction w with
    | nil => exact PaperWalk.nil _
    | cons e _ ih => exact PaperWalk.cons ((step_iff_paper hm _ _).mp e) ih
  · intro w; induction w with
    | nil => exact Walk.nil _
    | cons e _ ih => exact Walk.cons ((step_iff_paper hm _ _).mpr e) ih

theorem paper_diameter (m : Nat) (hm : 1≤m) :
    (∀ x y, Legal m x → Legal m y → ∃ k, PaperWalk m k x y ∧ k≤4*m+1) ∧
    (∃ x y, Legal m x ∧ Legal m y ∧ PaperWalk m (4*m+1) x y ∧
      ∀ k, PaperWalk m k x y → 4*m+1≤k) := by
  obtain ⟨hi,x,y,hx,hy,w,lo⟩ := diameter_odd_four_capacity_two m hm
  constructor
  · intro u v gu gv
    obtain ⟨k,p,b⟩ := hi u v ((good_iff_legal m u).mpr gu) ((good_iff_legal m v).mpr gv)
    exact ⟨k,(walks_iff hm u v).mp p,b⟩
  · exact ⟨x,y,(good_iff_legal _ _).mp hx,(good_iff_legal _ _).mp hy,(walks_iff hm x y).mp w,
      fun k p => lo k ((walks_iff hm x y).mpr p)⟩
#print axioms triangle_exact
#print axioms diameter_odd_four_capacity_two
#print axioms good_iff_legal
#print axioms step_iff_paper
#print axioms paper_diameter
end Supertokens
