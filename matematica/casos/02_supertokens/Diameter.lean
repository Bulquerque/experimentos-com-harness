import Theorem
set_option autoImplicit false
namespace Supertokens
def IsGlobalBound (m d : Nat) :=
  ∀ x y, Legal m x → Legal m y → ∃ k, PaperWalk m k x y ∧ k≤d
/-- The least uniform walk-length bound on the literal labelled graph. -/
theorem diameter_bound_iff (m d : Nat) (hm : 1≤m) :
    IsGlobalBound m d ↔ 4*m+1≤d := by
  obtain ⟨upper,x,y,lx,ly,_,lower⟩ := paper_diameter m hm
  constructor
  · intro b
    obtain ⟨k,w,kd⟩ := b x y lx ly
    exact Nat.le_trans (lower k w) kd
  · intro hd u v lu lv
    obtain ⟨k,w,kd⟩ := upper u v lu lv
    exact ⟨k,w,Nat.le_trans kd hd⟩
end Supertokens
#print axioms Supertokens.diameter_bound_iff
