import Certificate
set_option autoImplicit false
namespace M
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
theorem small (l r : Fin 9) (e : eligible l r) : cert l r = true := by
 have check : ∀ i j : Fin 9, (8 ≤ i.val+j.val ∨ 5 ≤ i.val ∨ 5 ≤ j.val) → cert i j = true := by decide
 exact check l r e

theorem sign_all (l r k : Nat) (ok : eligible l r) (par : k%2=(l+r)%2) :
 0 < sign l r * bias l r k := by
 if hl : 9≤l then
  obtain ⟨a, ha⟩ : ∃ a, l=a+5 := ⟨l-5,by omega⟩
  subst l
  have h1:=sign_all (a+3) r k (by unfold eligible; omega) (by omega)
  have h2:=sign_all (a+2) r (k+1) (by unfold eligible; omega) (by omega)
  have h3:=sign_all (a+1) r k (by unfold eligible; omega) (by omega)
  rw [lrec, Int.mul_add,Int.mul_add]
  have eq (d : Nat) (hd : 1≤d) : sign (a+d) r = sign (a+5) r := by
   unfold sign; split <;> split <;> omega
  rw [eq _ (by decide)] at h1 h2 h3
  omega
 else if hr : 9≤r then
  obtain ⟨a, ha⟩ : ∃ a, r=a+5 := ⟨r-5,by omega⟩
  subst r
  have h1:=sign_all l (a+3) k (by unfold eligible; omega) (by omega)
  have h2:=sign_all l (a+2) (k+1) (by unfold eligible; omega) (by omega)
  have h3:=sign_all l (a+1) k (by unfold eligible; omega) (by omega)
  rw [rrec,Int.mul_add,Int.mul_add]
  have eq (d : Nat) (hd : 1≤d) : sign l (a+d) = sign l (a+5) := by
   unfold sign; split <;> split <;> omega
  rw [eq _ (by decide)] at h1 h2 h3
  omega
 else
  have h:= accepted (k/2) l r (small ⟨l,by omega⟩ ⟨r,by omega⟩ ok)
  rwa [show 2*(k/2)+(l+r)%2=k by omega] at h
termination_by l+r
decreasing_by all_goals omega
#print axioms sign_all
end M
