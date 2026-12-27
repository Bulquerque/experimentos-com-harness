import LiteralOne
import LiteralThree
open Bicirculants BiSpectral Finset
namespace BiGraph
variable {p e : ℕ} [NeZero (p^(e+1))]
theorem involution_forces_two (hp:p.Prime) {x : ZMod (p^(e+1))} (x0:x≠0) (inv:x+x=0) : p=2 := by
  by_contra pn
  have odd := Nat.odd_iff.mp (show Odd (p^(e+1)) from (hp.odd_of_ne_two pn).pow)
  have D := val_double_of_nonzero x0 inv
  omega
private theorem atLeastFour (hn : 3≤N2 e) : 4≤N2 e := by
  cases e with
  | zero => contradiction
  | succ t =>
    have pos := Nat.two_pow_pos t
    change 4≤2^(t+1+1)
    rw [pow_succ,pow_succ];omega

/-- Classify by the common internal degree. The only remaining branch is a
four-spoke graph with no internal edges. No assumption of connectivity of
the within-layer graphs is made. -/
theorem reduce_to_four (hp:p.Prime) (hn:3≤p^(e+1))
    {A B S : Finset (ZMod (p^(e+1)))} (z:0∈S) (az:0∉A) (bz:0∉B)
    (ac:negClosed A) (bc:negClosed B) (da:A.card+S.card=4) (db:B.card+S.card=4)
    (conn:Connected (Tab A B S)) (dm:DistanceMagic (p^(e+1)) (Tab A B S)) :
    Nonempty (Iso (Tab A B S) (W (p^(e+1)))) ∨ (A=∅ ∧ B=∅) := by
  have nz : 0<S.card := card_pos.mpr ⟨0,z⟩
  have sz : A.card=0 ∨ A.card=1 ∨ A.card=2 ∨ A.card=3 := by omega
  rcases sz with d|d|d|d
  · right; exact ⟨card_eq_zero.mp d,card_eq_zero.mp (by omega)⟩
  · obtain ⟨h,hh,inv,ae⟩:=internal_one ac az d
    obtain ⟨k,hk,invk,be⟩:=internal_one bc bz (by omega)
    have pr:=involution_forces_two hp hh inv
    subst p
    have hv := (involution_unique h inv).resolve_left hh
    have kv := (involution_unique k invk).resolve_left hk
    obtain ⟨a,b,a0,b0,ab,se⟩:=norm_three z (by omega)
    rw [ae,be,se,hv,kv] at dm
    exact (one_table_impossible a0 b0 ab dm).elim
  · obtain ⟨b,b2,ae⟩:=internal_two ac az d
    obtain ⟨c,c2,be⟩:=internal_two bc bz (by omega)
    obtain ⟨a,a0,se⟩:=norm_two z (by omega)
    subst A;subst B;subst S
    rw [tab_two_eq] at conn dm ⊢
    exact Or.inl ((two_spoke_wreath_iff hp hn a b c b2 c2 a0 conn).mp dm)
  · obtain ⟨h,b,hh,inv,b2,_,_,ae⟩:=internal_three ac az d
    obtain ⟨k,c,hk,invk,c2,_,_,be⟩:=internal_three bc bz (by omega)
    have pr:=involution_forces_two hp hh inv
    subst p
    have hv := (involution_unique h inv).resolve_left hh
    have kv := (involution_unique k invk).resolve_left hk
    have se : S={0} := by
      obtain ⟨s,es⟩ := card_eq_one.mp (show S.card=1 by omega)
      have ss : (0 : ZZ e)=s := by simpa [es] using z
      simpa [←ss] using es
    rw [ae,be,se,hv,kv] at conn dm
    exact (triple_impossible (atLeastFour hn) b2 c2 conn dm).elim
#print axioms reduce_to_four
end BiGraph
