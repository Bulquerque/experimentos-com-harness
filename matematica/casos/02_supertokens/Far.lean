import Prepare
import Witness
set_option autoImplicit false
namespace Supertokens

theorem step_reverse {m : Nat} {x y : State} (e : Step m x y) : Step m y x := by
  cases e with
  | move t v hx hy he =>
    have eq : put (put x t v) t (get x t) = x := by cases t <;> rfl
    have h := Step.move (put x t v) t (get x t) hy (eq.symm ▸ hx) (by simpa using adj_symm he)
    simpa [eq] using h

theorem reverse {m k : Nat} {x y : State} (w : Walk m k x y) : Walk m k y x := by
  induction w with
  | nil => exact Walk.nil _
  | cons e w ih => exact append ih (Walk.cons (step_reverse e) (Walk.nil _))

theorem cd_symm (m : Nat) (a b : Int) : cd m a b=cd m b a := by
  unfold cd; repeat' split <;> omega
theorem L_symm (m : Nat) (x y : State) : L m x y=L m y x := by
  simp only [L]; rw [cd_symm m x.a y.a,cd_symm m x.b y.b,cd_symm m x.c y.c,cd_symm m x.d y.d]

theorem bridge {m a b : Nat} {x y X Y : State} (hx : Good m x) (hY : Good m Y)
    (hX : Good m X) (w : Walk m a x X) (v : Walk m b y Y)
    (hs : Light X) (hl : Loose Y) : ∃ k, Walk m k x y ∧ (k:Int) ≤ L m x y + 2*(a+b:Int) := by
  have mid := serialRoute hX hY hs hl
  have joined := append (append w mid) (reverse v)
  refine ⟨_,joined,?_⟩
  have l₁ := walk_bound (reverse w) hY
  have l₂ := walk_bound (reverse v) hx
  rw [L_symm m Y x,L_symm m y x] at l₂
  have cast := Int.toNat_of_nonneg (L_nonneg hX hY)
  omega

theorem route_Lplus6 {m : Nat} (hm : 2≤m) {x y : State} (hx : Good m x) (hy : Good m y) :
    ∃ k, Walk m k x y ∧ (k:Int) ≤ L m x y + 6 := by
  obtain ⟨⟨X,a,w,ha,hX,hs⟩,_⟩ := all_preps hm hx
  obtain ⟨_,⟨Y,b,v,hb,hY,hl⟩⟩ := all_preps hm hy
  obtain ⟨k,hk,hc⟩ := bridge hx hY hX w v hs hl
  exact ⟨k,hk,by omega⟩

theorem far_pairs {m : Nat} (hm : 2≤m) {x y : State} (hx : Good m x) (hy : Good m y)
    (h : L m x y ≤ 4*(m:Int)-5) : ∃ k, Walk m k x y ∧ k≤4*m+1 := by
  obtain ⟨k,hk,hc⟩ := route_Lplus6 hm hx hy
  exact ⟨k,hk,by omega⟩

theorem cd_at_most_m {m : Nat} (p q : Int) : cd m p q ≤ m := by unfold cd; repeat' split <;> omega
theorem uniform_upper {m : Nat} (hm : 2≤m) {x y : State} (hx : Good m x) (hy : Good m y) :
    ∃ k, Walk m k x y ∧ k≤4*m+6 := by
  have a := cd_at_most_m (m:=m) x.a y.a
  have b := cd_at_most_m (m:=m) x.b y.b
  have c := cd_at_most_m (m:=m) x.c y.c
  have d := cd_at_most_m (m:=m) x.d y.d
  obtain ⟨k,hk,hc⟩ := route_Lplus6 hm hx hy
  unfold L at hc
  exact ⟨k,hk,by omega⟩
#print axioms route_Lplus6
#print axioms uniform_upper
#print axioms far_pairs
end Supertokens
