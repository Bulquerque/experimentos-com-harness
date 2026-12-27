import Presentation
open Bicirculants BiSpectral Finset
namespace BiGraph
variable {e : ℕ}
noncomputable def parityMap (e : ℕ) : ZZ e →+* ZMod 2 :=
  ZMod.castHom (show 2∣N2 e by exact ⟨2^e,by unfold N2;rw [pow_succ,Nat.mul_comm]⟩) _
theorem parityMap_val (x : ZZ e) : (parityMap e x).val=x.val%2 := by
  rw [parityMap,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
theorem parity_half_zero (hn : 4≤N2 e) : parityMap e (half e)=0 := by
  apply ZMod.val_injective 2
  rw [parityMap_val,hval,ZMod.val_zero]
  cases e with
  | zero => contradiction
  | succ k => rw [pow_succ];omega

theorem parity_disconnected {A B S : Finset (ZZ e)} (ea : ∀x∈A,parityMap e x=0)
    (eb : ∀x∈B,parityMap e x=0) (es : ∀x∈S,parityMap e x=0) :
    ¬ Connected (Tab A B S) := by
  intro c
  have edge {x y : P (N2 e)} (w : Tab A B S x y) : parityMap e x.1=parityMap e y.1 := by
    rcases x with ⟨i,t⟩;rcases y with ⟨j,u⟩
    cases t <;> cases u
    · exact sub_eq_zero.mp ((map_sub (parityMap e) i j).symm.trans (ea _ w))
    · exact sub_eq_zero.mp ((map_sub (parityMap e) i j).symm.trans (es _ w))
    · exact (sub_eq_zero.mp ((map_sub (parityMap e) j i).symm.trans (es _ w))).symm
    · exact sub_eq_zero.mp ((map_sub (parityMap e) i j).symm.trans (eb _ w))
  have reach {y : P (N2 e)} (w : Reach (Tab A B S) (0,false) y) : parityMap e y.1=0 := by
    induction w with
    | nil => exact map_zero _
    | step _ adj ih => exact (edge adj).symm.trans ih
  have h:=reach (c _ (1,false))
  change parityMap e 1=0 at h
  rw [map_one] at h
  exact one_ne_zero h

theorem connected_odd_offset {A B S : Finset (ZZ e)} (c : Connected (Tab A B S)) :
    ∃ x, (x∈A ∨ x∈B ∨ x∈S) ∧ x.val%2=1 := by
  by_contra! H
  have zero (x:ZZ e) (h : x∈A ∨ x∈B ∨ x∈S) : parityMap e x=0 := by
    apply ZMod.val_injective 2; rw [parityMap_val,ZMod.val_zero]
    have := H x h; omega
  exact parity_disconnected (fun x m=>zero x (Or.inl m))
    (fun x m=>zero x (Or.inr (Or.inl m))) (fun x m=>zero x (Or.inr (Or.inr m))) c

theorem three_connected_odd (hn : 4≤N2 e) (b c : ZZ e)
    (con : Connected (Tab {half e,b,-b} {half e,c,-c} {0})) :
    b.val%2=1 ∨ c.val%2=1 := by
  by_contra! ne
  have bz : parityMap e b=0 := ZMod.val_injective 2 (by rw [parityMap_val,ZMod.val_zero];omega)
  have cz : parityMap e c=0 := ZMod.val_injective 2 (by rw [parityMap_val,ZMod.val_zero];omega)
  apply parity_disconnected _ _ _ con
  · intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with h|h|h <;> subst x <;> simp [parity_half_zero hn,bz]
  · intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with h|h|h <;> subst x <;> simp [parity_half_zero hn,cz]
  · intro x hx; simp only [mem_singleton] at hx
    subst x; exact map_zero _

theorem four_connected_unit (hn : 4≤N2 e) (b : ZZ e)
    (con : Connected (Tab ∅ ∅ {0,half e,b,b+half e})) : IsUnit b := by
  have odd : b.val%2=1 := by
    by_contra no
    have bz : parityMap e b=0 := ZMod.val_injective 2 (by rw [parityMap_val,ZMod.val_zero];omega)
    apply parity_disconnected (fun _ h=>False.elim (not_mem_empty _ h))
      (fun _ h=>False.elim (not_mem_empty _ h)) _ con
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with h|h|h|h <;> subst x <;> simp [parity_half_zero hn,bz]
  have cop : b.val.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)
  have u := (ZMod.isUnit_iff_coprime b.val (N2 e)).2 (cop.pow_right (e+1))
  rwa [ZMod.natCast_zmod_val] at u

#print axioms connected_odd_offset
#print axioms three_connected_odd
#print axioms four_connected_unit
end BiGraph
