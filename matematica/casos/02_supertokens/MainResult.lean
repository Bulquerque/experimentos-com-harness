import Double
set_option autoImplicit false
namespace Supertokens

theorem aSaving {m : Nat} {x y : State} (h : ¬FarSite m x.a y.a) : L m x y≤4*(m:Int)-1 := by
  have a := off_far m x.a y.a h
  have b := cd_at_most_m (m:=m) x.b y.b
  have c := cd_at_most_m (m:=m) x.c y.c
  have d := cd_at_most_m (m:=m) x.d y.d
  unfold L; omega

theorem goodD {m : Nat} {p q r : Int} (hp : InBounds m p) (hq : InBounds m q)
    (hr : InBounds m r) (pq : p≠q) (pr : p≠r) : Good m ⟨p,p,q,r⟩ :=
  ⟨hp,hp,hq,hr,fun h => pq h.2,fun h => pr h.2,fun h => pq h.1,fun h => pq h.1⟩
theorem goodL {m : Nat} {p q r s : Int} (hp : InBounds m p) (hq : InBounds m q)
    (hr : InBounds m r) (hs : InBounds m s) (l : Loose ⟨p,q,r,s⟩) : Good m ⟨p,q,r,s⟩ := by
  exact ⟨hp,hq,hr,hs,fun h => l.1 h.1,fun h => l.1 h.1,fun h => l.2.1 h.1,fun h => l.2.2.2.1 h.1⟩

set_option maxHeartbeats 1600000 in
theorem light_single {m : Nat} (hm : 2≤m) {x : State} (gx : Good m x) (lx : Light x)
    {p q r : Int} (hp : InBounds m p) (hq : InBounds m q) (hr : InBounds m r)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) : Within m x ⟨p,p,q,r⟩ := by
  by_cases free : ∃ a, InBounds m a ∧ Adj m p a ∧ a≠p ∧ a≠q ∧ a≠r
  · obtain ⟨a,ha,pa,ap,aq,ar⟩ := free
    let z : State := ⟨a,p,q,r⟩
    have lz : Loose z := by simp [z,Loose]; omega
    have gz : Good m z := goodL ha hp hq hr lz
    have e : Step m ⟨p,p,q,r⟩ z := Step.move _ .A a (goodD hp hq hr pq pr) gz pa
    apply finish gx gz (Walk.nil _) (Walk.cons e (Walk.nil _)) lx lz
    have h := L_le4m (m:=m) x z; omega
  · have gq : Adj m p q := by
      obtain ⟨a,ha,pa,ap,ar⟩ := neighbor_avoid hm hp r
      by_cases aq : a=q; simpa [aq] using pa
      exact False.elim (free ⟨a,ha,pa,ap,aq,ar⟩)
    have gr : Adj m p r := by
      obtain ⟨a,ha,pa,ap,aq⟩ := neighbor_avoid hm hp q
      by_cases ar : a=r; simpa [ar] using pa
      exact False.elim (free ⟨a,ha,pa,ap,aq,ar⟩)
    have opts : ¬FarSite m x.a p ∨ ¬FarSite m x.a q ∨ ¬FarSite m x.a r := by
      by_cases fp : FarSite m x.a p
      · by_cases fq : FarSite m x.a q
        · exact Or.inr (Or.inr (fun fr => not_three hm gx.1 hp hq hr pq qr pr fp fq fr))
        · exact Or.inr (Or.inl fq)
      · exact Or.inl fp
    rcases opts with fo | fo | fo
    · obtain ⟨b,hb,db,bd,bp⟩ := neighbor_avoid hm hq p
      have bo : b≠r := by intro eq; subst b; exact no_triangle hm hp hq hr gq db (adj_symm gr)
      let u : State := ⟨p,p,b,r⟩
      let z : State := ⟨p,q,b,r⟩
      have gu : Good m u := goodD hp hb hr (by omega) (by omega)
      have lz : Loose z := by simp [z,Loose]; omega
      have gz : Good m z := goodL hp hq hb hr lz
      have e : Step m ⟨p,p,q,r⟩ u := Step.move _ .C b (goodD hp hq hr pq pr) gu db
      have f : Step m u z := Step.move _ .B q gu gz gq
      apply finish gx gz (Walk.nil _) (Walk.cons e (Walk.cons f (Walk.nil _))) lx lz
      have bound : L m x z ≤ 4*(m:Int)-1 := aSaving fo
      omega
    · obtain ⟨b,hb,db,bd,bp⟩ := neighbor_avoid hm hq p
      have bo : b≠r := by intro eq; subst b; exact no_triangle hm hp hq hr gq db (adj_symm gr)
      let u : State := ⟨p,p,b,r⟩
      let z : State := ⟨q,p,b,r⟩
      have gu : Good m u := goodD hp hb hr (by omega) (by omega)
      have lz : Loose z := by simp [z,Loose]; omega
      have gz : Good m z := goodL hq hp hb hr lz
      have e : Step m ⟨p,p,q,r⟩ u := Step.move _ .C b (goodD hp hq hr pq pr) gu db
      have f : Step m u z := Step.move _ .A q gu gz gq
      apply finish gx gz (Walk.nil _) (Walk.cons e (Walk.cons f (Walk.nil _))) lx lz
      have bound : L m x z ≤ 4*(m:Int)-1 := aSaving fo
      omega
    · obtain ⟨b,hb,db,bd,bp⟩ := neighbor_avoid hm hr p
      have bo : b≠q := by intro eq; subst b; exact no_triangle hm hp hr hq gr db (adj_symm gq)
      let u : State := ⟨p,p,q,b⟩
      let z : State := ⟨r,p,q,b⟩
      have gu : Good m u := goodD hp hq hb (by omega) (by omega)
      have lz : Loose z := by simp [z,Loose]; omega
      have gz : Good m z := goodL hr hp hq hb lz
      have e : Step m ⟨p,p,q,r⟩ u := Step.move _ .D b (goodD hp hq hr pq pr) gu db
      have f : Step m u z := Step.move _ .A r gu gz gr
      apply finish gx gz (Walk.nil _) (Walk.cons e (Walk.cons f (Walk.nil _))) lx lz
      have bound : L m x z ≤ 4*(m:Int)-1 := aSaving fo
      omega

theorem normalized {y : State} (h : ¬Loose y) :
    ∃ p : Perm, (perm p y).a=(perm p y).b := by
  by_cases eq : y.a=y.b; exact ⟨.ab,eq⟩
  by_cases eq : y.a=y.c; exact ⟨.ac,eq⟩
  by_cases eq : y.a=y.d; exact ⟨.ad,eq⟩
  by_cases eq : y.b=y.c; exact ⟨.bc,eq.symm⟩
  by_cases eq : y.b=y.d; exact ⟨.bd,eq.symm⟩
  refine ⟨.cd,?_⟩; simp only [perm]; unfold Loose at h; omega

theorem canonical_target {m : Nat} (hm : 2≤m) {x y : State} (gx : Good m x) (gy : Good m y)
    (eq : y.a=y.b) (h : Light x ∨ ¬Light y) : Within m x y := by
  cases y with
  | mk p b q r =>
    simp only at eq; subst b
    have hp : InBounds m p := gy.1
    have hq : InBounds m q := gy.2.2.1
    have hr : InBounds m r := gy.2.2.2.1
    have pq : p≠q := fun e => gy.2.2.2.2.1 ⟨rfl,e⟩
    have pr : p≠r := fun e => gy.2.2.2.2.2.1 ⟨rfl,e⟩
    by_cases qr : q=r
    · subst r; exact any_double hm gx hp hq pq
    · have lx : Light x := by
        rcases h with h | h; exact h
        exact False.elim (h (by simp [Light]; omega))
      exact light_single hm gx lx hp hq hr pq pr qr

theorem to_nonloose {m : Nat} (hm : 2≤m) {x y : State} (gx : Good m x) (gy : Good m y)
    (ly : ¬Loose y) (h : Light x ∨ ¬Light y) : Within m x y := by
  obtain ⟨p,eq⟩ := normalized ly
  apply within_perm p
  apply canonical_target hm (perm_good p gx) (perm_good p gy) eq
  rcases h with h|h
  · exact Or.inl (perm_light p h)
  · exact Or.inr (fun k => h (by simpa only [perm_inv] using perm_light p k))

theorem light_all {m : Nat} (hm : 2≤m) {x y : State} (gx : Good m x) (gy : Good m y)
    (lx : Light x) : Within m x y := by
  by_cases lo : Loose y
  · apply finish gx gy (Walk.nil _) (Walk.nil _) lx lo
    have b := L_le4m (m:=m) x y; omega
  · exact to_nonloose hm gx gy lo (Or.inl lx)

theorem upper_all_pairs {m : Nat} (hm : 2≤m) {x y : State} (gx : Good m x) (gy : Good m y) :
    Within m x y := by
  by_cases lx : Light x; exact light_all hm gx gy lx
  by_cases ly : Light y; exact within_rev (light_all hm gy gx ly)
  have lo : ¬Loose y := by intro h; apply ly; unfold Loose at h; unfold Light; omega
  exact to_nonloose hm gx gy lo (Or.inr ly)

-- Standard diameter characterization: every pair has a walk of length ≤d,
-- and a valid pair has distance exactly d (walk exists and none is shorter).
def DiameterSpec (m d : Nat) : Prop :=
  (∀ x y, Good m x → Good m y → ∃ k, Walk m k x y ∧ k≤d) ∧
  (∃ x y, Good m x ∧ Good m y ∧ Walk m d x y ∧ ∀ k, Walk m k x y → d≤k)

theorem diameter_odd_ge5 (m : Nat) (hm : 2≤m) : DiameterSpec m (4*m+1) := by
  exact ⟨fun _ _ gx gy => upper_all_pairs hm gx gy,
    ⟨start, goal m, good_start (by omega), good_goal hm, witness_exact m hm⟩⟩
#print axioms diameter_odd_ge5
end Supertokens
