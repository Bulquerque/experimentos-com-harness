import Rose
import FourIso
import OrbitPresentation

open Bicirculants BiSpectral Finset
namespace BiGraph

private noncomputable def fourBaseAny (n t : ℕ) [NeZero n] (eq:n=2*t) (ht:0<t) (hn:3≤n) :
    Iso (Tab ∅ ∅ ({0,(t:ZMod n),1,1+(t:ZMod n)}:Finset (ZMod n))) (W n) := by
  subst n;exact four_to_wreath t ht hn

theorem all_presentations {p e:ℕ} [NeZero (p^(e+1))]
    (hp:p.Prime) (hn:3≤p^(e+1)) {A B S:Finset (ZMod (p^(e+1)))}
    (z:0∈S) (az:0∉A) (bz:0∉B) (ac:negClosed A) (bc:negClosed B)
    (da:A.card+S.card=4) (db:B.card+S.card=4) (conn:Connected (Tab A B S)) :
    DistanceMagic (p^(e+1)) (Tab A B S) ↔ Nonempty (Iso (Tab A B S) (W (p^(e+1)))) := by
  apply tab_classification_if_canonical_four hp hn z az bz ac bc da db conn
  intro h;subst p
  exact ⟨fourBaseAny _ (2^e) (by change 2^(e+1)=2*2^e;rw [pow_succ,mul_comm]) (pow_pos (by decide) _) hn⟩

/-- Literal general classification. OrbitChart is a bijection enumerating all
vertices in two cycles, and invariance under simultaneous unit shift. -/
theorem bicirculant_prime_power_iff {X:Type} (g:Adj X) {p e:ℕ}
    (hp:p.Prime) (hn:3≤p^(e+1)) (simple:Simple g) (conn:Connected g)
    (quartic:Tetravalent g) (chart:OrbitChart g (p^(e+1))) :
    DistanceMagic (p^(e+1)) g ↔ Nonempty (Iso g (W (p^(e+1)))) := by
  letI : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  constructor
  · rintro ⟨k,f,dm⟩
    obtain ⟨A,B,S,⟨I⟩,z,az,bz,ac,bc,da,db⟩:=orbit_presentation chart simple conn quartic
    have d:DistanceMagic (p^(e+1)) (Tab A B S):=⟨_,_,(symmIso I).pullLabel dm⟩
    obtain ⟨J⟩ := (all_presentations hp hn z az bz ac bc da db (Orbit.transferConnected I conn)).mp d
    exact ⟨compIso I J⟩
  · rintro ⟨I⟩;exact wreath_implies_magic hn I

#print axioms all_presentations
#print axioms bicirculant_prime_power_iff
end BiGraph
