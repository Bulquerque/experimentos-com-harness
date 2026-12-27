import Classification
import OrdinaryOrbits
open Bicirculants
namespace BiGraph
theorem ordinary_prime_power_iff {X:Type} (g : Adj X) {p e : ℕ}
    (hp : p.Prime) (hn : 3≤p^(e+1)) (simple : Simple g) (conn : Connected g)
    (quartic : Tetravalent g) (orbits : TwoEqualOrbits g (p^(e+1))) :
    DistanceMagic (p^(e+1)) g ↔ Nonempty (Iso g (W (p^(e+1)))) := by
  letI : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact bicirculant_prime_power_iff g hp hn simple conn quartic (two_cycle_chart orbits)

theorem self_reverse_transport {X Y:Type} {g:Adj X} {h:Adj Y} {n:ℕ}
    (I:Iso g h) (hr:SelfReverse n h) : SelfReverse n g := by
  obtain ⟨k,f,law,J,opp⟩:=hr
  let K:=compIso (compIso I J) (symmIso I)
  refine ⟨k,fun x=>f (I.toF x),I.pullLabel law,K,?_⟩
  intro x
  change f (I.toF x)+f (I.toF (I.fromF (J.toF (I.toF x))))=_
  rw [I.right];exact opp _

theorem ordinary_self_reverse {X:Type} (g : Adj X) {p e : ℕ}
    (hp : p.Prime) (hn : 3≤p^(e+1)) (simple : Simple g) (conn : Connected g)
    (quartic : Tetravalent g) (orbits : TwoEqualOrbits g (p^(e+1)))
    (magic : DistanceMagic (p^(e+1)) g) : SelfReverse (p^(e+1)) g := by
  obtain ⟨I⟩ := (ordinary_prime_power_iff g hp hn simple conn quartic orbits).mp magic
  exact self_reverse_transport I (wreath_self_reverse hn)

#print axioms ordinary_prime_power_iff
#print axioms ordinary_self_reverse
end BiGraph
