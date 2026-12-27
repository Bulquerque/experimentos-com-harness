import Antipodes
set_option autoImplicit false
namespace Supertokens

def Within (m : Nat) (x y : State) := ∃ k, Walk m k x y ∧ k≤4*m+1
theorem within_rev {m : Nat} {x y : State} (h : Within m x y) : Within m y x := by
  obtain ⟨k,w,b⟩ := h; exact ⟨k,reverse w,b⟩
theorem within_perm {m : Nat} {x y : State} (p : Perm) (h : Within m (perm p x) (perm p y)) :
    Within m x y := by
  obtain ⟨k,w,b⟩ := h
  exact ⟨k,by simpa only [perm_inv] using perm_walk p w,b⟩
theorem L_le4m {m : Nat} (x y : State) : L m x y ≤ 4*(m:Int) := by
  have a := cd_at_most_m (m:=m) x.a y.a
  have b := cd_at_most_m (m:=m) x.b y.b
  have c := cd_at_most_m (m:=m) x.c y.c
  have d := cd_at_most_m (m:=m) x.d y.d
  unfold L; omega
theorem finish {m a b : Nat} {x y X Y : State} (gX : Good m X) (gY : Good m Y)
    (w : Walk m a x X) (v : Walk m b y Y) (hs : Light X) (hl : Loose Y)
    (bound : (a:Int) + L m X Y + b ≤ 4*(m:Int)+1) : Within m x y := by
  have joined := append (append w (serialRoute gX gY hs hl)) (reverse v)
  have cs := Int.toNat_of_nonneg (L_nonneg gX gY)
  exact ⟨_,joined,by omega⟩

theorem pairGoal {m : Nat} {u v a b A B C D : Int} (hu : InBounds m u) (hv : InBounds m v)
    (uv : u≠v) (E : Esc m u v a b) (o : Orients u a A B) (p : Orients v b C D) :
    Walk m 2 ⟨u,u,v,v⟩ ⟨A,B,C,D⟩ ∧ Good m ⟨A,B,C,D⟩ ∧ Loose ⟨A,B,C,D⟩ := by
  rcases E with ⟨ha,hb,ua,vb,au,av,bu,bv,ab⟩
  rcases o with ⟨Aeq,Beq⟩ | ⟨Aeq,Beq⟩ <;> rcases p with ⟨Ceq,Deq⟩ | ⟨Ceq,Deq⟩ <;> subst A <;> subst B <;> subst C <;> subst D
  all_goals
    constructor
    · first
      | refine Walk.cons (Step.move _ .B a ?_ ?_ ua) (Walk.cons (Step.move _ .D b ?_ ?_ vb) (Walk.nil _))
      | refine Walk.cons (Step.move _ .B a ?_ ?_ ua) (Walk.cons (Step.move _ .C b ?_ ?_ vb) (Walk.nil _))
      | refine Walk.cons (Step.move _ .A a ?_ ?_ ua) (Walk.cons (Step.move _ .D b ?_ ?_ vb) (Walk.nil _))
      | refine Walk.cons (Step.move _ .A a ?_ ?_ ua) (Walk.cons (Step.move _ .C b ?_ ?_ vb) (Walk.nil _))
      all_goals simp only [Good,put,InBounds] at * <;> omega
    · simp only [Good,Loose,InBounds] at * <;> omega

theorem doubleFinish {m k : Nat} (hm : 2≤m) {s X : State} {u v a b : Int}
    (w : Walk m k s X) (gx : Good m X) (lx : Light X)
    (hu : InBounds m u) (hv : InBounds m v) (uv : u≠v) (E : Esc m u v a b)
    {g h : Int} (g₁ : g=0 ∨ (g=1 ∧ CanSave m X.a X.b u a))
    (g₂ : h=0 ∨ (h=1 ∧ CanSave m X.c X.d v b))
    (enough : (k:Int)+1≤g+h) : Within m s ⟨u,u,v,v⟩ := by
  obtain ⟨A,B,o,v₁⟩ := pairSelect hm gx.1 gx.2.1 hu E.ha (Ne.symm E.au) g₁
  obtain ⟨C,D,p,v₂⟩ := pairSelect hm gx.2.2.1 gx.2.2.2.1 hv E.hb (Ne.symm E.bv) g₂
  obtain ⟨wk,gy,ly⟩ := pairGoal hu hv uv E o p
  apply finish gx gy w wk lx ly
  simp only [L]; omega

theorem light_double {m : Nat} (hm : 2≤m) {x : State} (gx : Good m x) (lx : Light x)
    {u v : Int} (hu : InBounds m u) (hv : InBounds m v) (uv : u≠v) : Within m x ⟨u,u,v,v⟩ := by
  obtain ⟨a,b,E⟩ := any_esc hm hu hv
  by_cases h : x.a=x.b
  · have cd : x.c≠x.d := by unfold Light at lx; omega
    apply doubleFinish hm (Walk.nil _) gx lx hu hv uv E (g:=0) (h:=1) (Or.inl rfl)
      (Or.inr ⟨rfl,fun K => cd K.1⟩) (by decide)
  · exact doubleFinish hm (Walk.nil _) gx lx hu hv uv E (g:=1) (h:=0)
      (Or.inr ⟨rfl,fun K => h K.1⟩) (Or.inl rfl) (by decide)

theorem aligned_oriented {m : Nat} (hm : 2≤m) {p q u v : Int}
    (hp : InBounds m p) (hq : InBounds m q) (hu : InBounds m u) (hv : InBounds m v)
    (pq : p≠q) (uv : u≠v) (ori : Adj m p q ∨ ¬Adj m u v) :
    Within m ⟨p,p,q,q⟩ ⟨u,u,v,v⟩ := by
  obtain ⟨a,b,E,save⟩ := choose_aligned_esc hm hp hq hu hv uv ori
  rcases save with g | h
  · obtain ⟨r,hr,qr,rq,rp⟩ := neighbor_avoid hm hq p
    let X : State := ⟨p,p,r,q⟩
    have gx : Good m X := by simp only [X,Good,InBounds] at *; omega
    have lx : Light X := by simp only [X,Light]; omega
    have e : Step m ⟨p,p,q,q⟩ X := Step.move _ .C r (by simp [Good,InBounds] at * <;> omega) gx qr
    exact doubleFinish hm (Walk.cons e (Walk.nil _)) gx lx hu hv uv E (g:=1) (h:=1)
      (Or.inr ⟨rfl,g⟩) (Or.inr ⟨rfl,fun K => rq K.1⟩) (by decide)
  · obtain ⟨r,hr,pr,rp,rq⟩ := neighbor_avoid hm hp q
    let X : State := ⟨r,p,q,q⟩
    have gx : Good m X := by simp only [X,Good,InBounds] at *; omega
    have lx : Light X := by simp only [X,Light]; omega
    have e : Step m ⟨p,p,q,q⟩ X := Step.move _ .A r (by simp [Good,InBounds] at * <;> omega) gx pr
    exact doubleFinish hm (Walk.cons e (Walk.nil _)) gx lx hu hv uv E (g:=1) (h:=1)
      (Or.inr ⟨rfl,fun K => rp K.1⟩) (Or.inr ⟨rfl,h⟩) (by decide)

theorem any_double {m : Nat} (hm : 2≤m) {x : State} (gx : Good m x)
    {u v : Int} (hu : InBounds m u) (hv : InBounds m v) (uv : u≠v) : Within m x ⟨u,u,v,v⟩ := by
  by_cases lx : Light x
  · exact light_double hm gx lx hu hv uv
  by_cases aligned : x.a=x.b
  · have equal : x.c=x.d := by unfold Good Light at *; omega
    have pq : x.a≠x.c := by unfold Good at gx; omega
    have ex : x=⟨x.a,x.a,x.c,x.c⟩ := by cases x; simp_all
    rw [ex]
    by_cases vnear : Adj m u v
    · exact within_rev (aligned_oriented hm hu hv gx.1 gx.2.2.1 uv pq (Or.inl vnear))
    · exact aligned_oriented hm gx.1 gx.2.2.1 hu hv pq uv (Or.inr vnear)
  · have cd : x.c≠x.d := by unfold Good Light at *; omega
    have others : (x.c=x.a ∧ x.d=x.b) ∨ (x.d=x.a ∧ x.c=x.b) := by unfold Light at lx; omega
    obtain ⟨a,b,E⟩ := any_esc hm hu hv
    obtain ⟨r,hr,ar,ra,rb⟩ := neighbor_avoid hm gx.1 x.b
    let X := put x .A r
    have gX : Good m X := by simp only [X,Good,put,InBounds] at *; omega
    have lX : Light X := by simp only [X,Light,put] at *; omega
    have e := Step.move x .A r gx gX ar
    exact doubleFinish hm (Walk.cons e (Walk.nil _)) gX lX hu hv uv E (g:=1) (h:=1)
      (Or.inr ⟨rfl,fun K => rb K.1⟩) (Or.inr ⟨rfl,fun K => cd K.1⟩) (by decide)

#print axioms any_double
end Supertokens
