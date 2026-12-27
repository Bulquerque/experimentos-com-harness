import Cases
import FourCombined
open Bicirculants BiSpectral Finset
namespace BiGraph
theorem rose_window_parameters {p e:ℕ} [NeZero (p^(e+1))] (hp:p.Prime) (hn:3≤p^(e+1))
    (a r:ZMod (p^(e+1))) (ha:a≠0) (hr:r+r≠0) :
    DistanceMagic (p^(e+1)) (Two 1 r a) ↔
    (r=1 ∨ r= -1) ∧ (a=2 ∨ a= -2) := by
  have h1 : (1:ZMod (p^(e+1)))+1≠0 := by
    intro h
    have eq : ((2:Nat):ZMod (p^(e+1)))=0 := by norm_num at *;exact h
    have w:=congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at w
    omega
  simpa only [one_add_one_eq_two] using two_spoke_iff hp h1 hr ha

theorem tab_classification_if_canonical_four {p e:ℕ} [NeZero (p^(e+1))]
    (hp:p.Prime) (hn:3≤p^(e+1)) {A B S:Finset (ZMod (p^(e+1)))}
    (z:0∈S) (az:0∉A) (bz:0∉B) (ac:negClosed A) (bc:negClosed B)
    (da:A.card+S.card=4) (db:B.card+S.card=4)
    (conn:Connected (Tab A B S))
    (canonical : p=2 → Nonempty (Iso (Tab ∅ ∅ ({0,half e,1,1+half e}:Finset (ZZ e))) (W (N2 e)))) :
    DistanceMagic (p^(e+1)) (Tab A B S) ↔ Nonempty (Iso (Tab A B S) (W (p^(e+1)))) := by
  constructor
  · intro dm
    rcases reduce_to_four hp hn z az bz ac bc da db conn dm with done|⟨rfl,rfl⟩
    · exact done
    simp only [card_empty,zero_add] at da
    by_cases h:p=2
    · subst p
      exact four_even_from_base_iso (by change 4 ≤ 2 ^ (e+1);cases e <;> simp_all [N2,pow_succ] <;> omega) z da (canonical rfl) conn dm
    · letI : Fact p.Prime := ⟨hp⟩
      have odd:p%2=1 := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr h
      have odd' : p^(e+1)%2=1 := by rw [Nat.pow_mod,odd,one_pow];decide
      exact (no_four_odd odd' z da dm).elim
  · rintro ⟨I⟩;exact wreath_implies_magic hn I
#print axioms rose_window_parameters
#print axioms tab_classification_if_canonical_four
end BiGraph
