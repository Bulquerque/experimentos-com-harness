import Far
set_option autoImplicit false
namespace Supertokens

-- Far is exact antipodality on an odd ring in canonical integer coordinates.
def FarSite (m : Nat) (p u : Int) : Prop := u-p=m ∨ u-p= -(m:Int) ∨ u-p=(m:Int)+1 ∨ u-p= -((m:Int)+1)
theorem far_iff (m : Nat) (p u : Int) : cd m p u=(m:Int) ↔ FarSite m p u := by
  unfold cd FarSite; repeat' split <;> omega
theorem off_far (m : Nat) (p u : Int) (h : ¬FarSite m p u) : cd m p u ≤ (m:Int)-1 := by
  have h₁ := cd_at_most_m (m:=m) p u
  have h₂ : cd m p u ≠ (m:Int) := fun e => h ((far_iff m p u).mp e)
  omega
-- Three distinct canonical sites cannot all be antipodes of one point.
theorem not_three {m : Nat} (hm : 2≤m) {p a b c : Int}
    (hp : InBounds m p) (ha : InBounds m a) (hb : InBounds m b) (hc : InBounds m c)
    (ab : a≠b) (bc : b≠c) (ac : a≠c)
    (fa : FarSite m p a) (fb : FarSite m p b) (fc : FarSite m p c) : False := by
  unfold FarSite InBounds at *; omega

-- The bipartite antipode relation has no four-cycle.
theorem no_rectangle {m : Nat} (hm : 2≤m) {p q u v : Int}
    (hp : InBounds m p) (hq : InBounds m q) (hu : InBounds m u) (hv : InBounds m v)
    (pq : p≠q) (uv : u≠v)
    (pu : FarSite m p u) (pv : FarSite m p v) (qu : FarSite m q u) (qv : FarSite m q v) : False := by
  unfold FarSite InBounds at *; omega

theorem common_right {m : Nat} (hm : 2≤m) {p q : Int} (hp : InBounds m p) (hq : InBounds m q)
    (eq : p+1=q) : ∃ z, InBounds m z ∧ FarSite m p z ∧ FarSite m q z := by
  by_cases h : p<(m:Int)
  · refine ⟨p+m+1,?_⟩; unfold FarSite InBounds at *; omega
  · refine ⟨p-m,?_⟩; unfold FarSite InBounds at *; omega
theorem common_far {m : Nat} (hm : 2≤m) {p q : Int} (hp : InBounds m p) (hq : InBounds m q)
    (adj : Adj m p q) : ∃ z, InBounds m z ∧ FarSite m p z ∧ FarSite m q z := by
  rcases adj with r | l | ⟨a,b⟩ | ⟨a,b⟩
  · exact common_right hm hp hq r
  · obtain ⟨z,hz,f,g⟩ := common_right hm hq hp l; exact ⟨z,hz,g,f⟩
  · refine ⟨(m:Int),?_⟩; unfold FarSite InBounds at *; omega
  · refine ⟨(m:Int),?_⟩; unfold FarSite InBounds at *; omega

def CanSave (m : Nat) (p q u v : Int) : Prop := ¬(p=q ∧ FarSite m p u ∧ FarSite m p v)
def Orients (u a x y : Int) : Prop := (x=u ∧ y=a) ∨ (x=a ∧ y=u)
theorem pairSelect {m : Nat} (hm : 2≤m) {p q u v : Int}
    (hp : InBounds m p) (hq : InBounds m q) (hu : InBounds m u) (hv : InBounds m v)
    (uv : u≠v) {s : Int} (hs : s=0 ∨ (s=1 ∧ CanSave m p q u v)) :
    ∃ a b, Orients u v a b ∧ cd m p a + cd m q b ≤ 2*(m:Int)-s := by
  have pu := cd_at_most_m (m:=m) p u
  have pv := cd_at_most_m (m:=m) p v
  have qu := cd_at_most_m (m:=m) q u
  have qv := cd_at_most_m (m:=m) q v
  rcases hs with z | ⟨z,save⟩
  · exact ⟨u,v,Or.inl ⟨rfl,rfl⟩,by omega⟩
  by_cases d : cd m p u + cd m q v ≤ 2*(m:Int)-s
  · exact ⟨u,v,Or.inl ⟨rfl,rfl⟩,d⟩
  refine ⟨v,u,Or.inr ⟨rfl,rfl⟩,?_⟩
  apply Classical.byContradiction; intro bad
  have fu := (far_iff m p u).mp (by omega)
  have fv := (far_iff m p v).mp (by omega)
  have gu := (far_iff m q u).mp (by omega)
  have gv := (far_iff m q v).mp (by omega)
  by_cases pq : p=q
  · exact save ⟨pq,fu,fv⟩
  · exact no_rectangle hm hp hq hu hv pq uv fu fv gu gv

structure Esc (m : Nat) (u v a b : Int) : Prop where
  ha : InBounds m a
  hb : InBounds m b
  ua : Adj m u a
  vb : Adj m v b
  au : a≠u
  av : a≠v
  bu : b≠u
  bv : b≠v
  ab : a≠b

theorem extend_esc {m : Nat} (hm : 2≤m) {u v a : Int} (hu : InBounds m u) (hv : InBounds m v)
    (ha : InBounds m a) (ua : Adj m u a) (au : a≠u) (av : a≠v) :
    ∃ b, Esc m u v a b := by
  by_cases e : Adj m u v
  · obtain ⟨b,hb,vb,bv,bu⟩ := neighbor_avoid hm hv u
    have ab : a≠b := by intro h; subst b; exact no_triangle hm hu hv ha e vb (adj_symm ua)
    exact ⟨b,⟨ha,hb,ua,vb,au,av,bu,bv,ab⟩⟩
  · obtain ⟨b,hb,vb,bv,ba⟩ := neighbor_avoid hm hv a
    exact ⟨b,⟨ha,hb,ua,vb,au,av,by intro h; subst b; exact e (adj_symm vb),bv,Ne.symm ba⟩⟩

theorem any_esc {m : Nat} (hm : 2≤m) {u v : Int} (hu : InBounds m u) (hv : InBounds m v) :
    ∃ a b, Esc m u v a b := by
  obtain ⟨a,ha,ua,au,av⟩ := neighbor_avoid hm hu v
  obtain ⟨b,hb⟩ := extend_esc hm hu hv ha ua au av
  exact ⟨a,b,hb⟩

-- If the doubled source sites p,q are adjacent, their sets of far sites
-- overlap, whereas the four distinct destinations in an escape do not.
theorem choose_aligned_esc {m : Nat} (hm : 2≤m) {p q u v : Int}
    (hp : InBounds m p) (hq : InBounds m q) (hu : InBounds m u) (hv : InBounds m v)
    (uv : u≠v) (orient : Adj m p q ∨ ¬Adj m u v) :
    ∃ a b, Esc m u v a b ∧ (CanSave m p p u a ∨ CanSave m q q v b) := by
  rcases orient with edge | apart
  · obtain ⟨a,b,E⟩ := any_esc hm hu hv
    obtain ⟨z,hz,pz,qz⟩ := common_far hm hp hq edge
    refine ⟨a,b,E,?_⟩
    by_cases S : CanSave m p p u a
    · exact Or.inl S
    · right
      intro F
      have pu : FarSite m p u := by apply Classical.byContradiction; intro h; exact S (fun K => h K.2.1)
      have pa : FarSite m p a := by apply Classical.byContradiction; intro h; exact S (fun K => h K.2.2)
      have zu : z=u ∨ z=a := by
        by_cases zu : z=u; exact Or.inl zu
        by_cases za : z=a; exact Or.inr za
        exact False.elim (not_three hm hp hu E.ha hz (Ne.symm E.au) (Ne.symm za) (Ne.symm zu) pu pa pz)
      rcases zu with z' | z'
      · subst z; exact not_three hm hq hv E.hb hu (Ne.symm E.bv) E.bu (Ne.symm uv) F.2.1 F.2.2 qz
      · subst z; exact not_three hm hq hv E.hb E.ha (Ne.symm E.bv) (Ne.symm E.ab) (Ne.symm E.av) F.2.1 F.2.2 qz
  · obtain ⟨ap,am,np,nm,pm,pu,mu⟩ := nbhd hm hu
    have select : ∃ a, InBounds m a ∧ Adj m u a ∧ a≠u ∧ ¬(FarSite m p u ∧ FarSite m p a) := by
      by_cases h : FarSite m p u ∧ FarSite m p (plus m u)
      · refine ⟨minus m u,am,nm,mu,?_⟩
        intro h'; exact not_three hm hp hu ap am (Ne.symm pu) pm (Ne.symm mu) h.1 h.2 h'.2
      · exact ⟨plus m u,ap,np,pu,h⟩
    obtain ⟨a,ha,ua,au,good⟩ := select
    have av : a≠v := fun eq => apart (eq ▸ ua)
    obtain ⟨b,E⟩ := extend_esc hm hu hv ha ua au av
    exact ⟨a,b,E,Or.inl (fun h => good h.2)⟩

end Supertokens
