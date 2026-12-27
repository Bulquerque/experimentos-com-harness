import FourLiteral
import ConnectedParity
open Bicirculants BiSpectral Finset
namespace BiGraph
theorem four_even_from_base_iso {e:ℕ} (hn:4≤N2 e) {S:Finset (ZZ e)} (s0:0∈S) (card:S.card=4)
    (w : Nonempty (Iso (Tab ∅ ∅ ({0,half e,1,1+half e}:Finset (ZZ e))) (W (N2 e))))
    (conn:Connected (Tab ∅ ∅ S)) (magic:DistanceMagic (N2 e) (Tab ∅ ∅ S)) :
    Nonempty (Iso (Tab ∅ ∅ S) (W (N2 e))) := by
  obtain ⟨b,_,_,rfl⟩:=four_criterion s0 card magic
  obtain ⟨u,rfl⟩:=four_connected_unit hn b conn
  obtain ⟨w'⟩:=w
  exact ⟨compIso (symmIso (scale_four u)) w'⟩
#print axioms four_even_from_base_iso
end BiGraph
