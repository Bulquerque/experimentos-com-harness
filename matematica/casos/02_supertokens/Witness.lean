import Core
set_option autoImplicit false
namespace Supertokens

def start : State := ⟨0,0,1,1⟩
def goal (m : Nat) : State := ⟨m,m,(m:Int)+2,(m:Int)+2⟩

theorem good_start {m : Nat} (hm : 1 ≤ m) : Good m start := by
  simp [Good, InBounds, start] <;> omega
theorem good_goal {m : Nat} (hm : 2 ≤ m) : Good m (goal m) := by
  simp [Good, InBounds, goal] <;> omega

-- The first mover cannot go to the other occupied pile. Its remaining
-- distance still equals m; no first move pays down the initial potential.
theorem first_stalled {m : Nat} (hm : 2 ≤ m) {x : State} (e : Step m start x) :
    L m x (goal m) = 4*(m:Int) := by
  have ca : cd m 0 m = m := by unfold cd; split <;> split <;> omega
  have cb : cd m 1 ((m:Int)+2) = m := by unfold cd; split <;> split <;> omega
  have cc : cd m (2*(m:Int)) m = m := by unfold cd; split <;> split <;> omega
  have cd' : cd m 2 ((m:Int)+2) = m := by unfold cd; split <;> split <;> omega
  cases e with
  | move i v _ hy he =>
    cases i <;> simp only [put,get,start,goal,L] at *
    · have h : v=2*(m:Int) := by clear ca cb cc cd'; simp [Good,InBounds,Adj] at hy he; omega
      rw [h,ca,cb,cc]; omega
    · have h : v=2*(m:Int) := by clear ca cb cc cd'; simp [Good,InBounds,Adj] at hy he; omega
      rw [h,ca,cb,cc]; omega
    · have h : v=2 := by clear ca cb cc cd'; simp [Good,InBounds,Adj] at hy he; omega
      rw [h,ca,cb,cd']; omega
    · have h : v=2 := by clear ca cb cc cd'; simp [Good,InBounds,Adj] at hy he; omega
      rw [h,ca,cb,cd']; omega

theorem witness_lower {m k : Nat} (hm : 2 ≤ m) (w : Walk m k start (goal m)) :
    4*m+1 ≤ k := by
  generalize hs : start = s at w
  generalize ht : goal m = t at w
  cases w with
  | nil => have eq := congrArg State.a (hs.trans ht.symm); simp [start,goal] at eq; omega
  | cons e w =>
    subst s; subst t
    have h₁ := first_stalled hm e
    have h₂ := walk_bound w (good_goal hm)
    rw [L_self] at h₂
    omega

-- Move A around the outside, then C and D round the opposite side, and
-- finish B via site 1, now vacated. All states are bona fide capacity-2 states.
theorem witness_walk (m : Nat) (hm : 2 ≤ m) : Walk m (4*m+1) start (goal m) := by
  let M : Int := m
  let p : State := ⟨2*M,0,1,1⟩
  let q : State := ⟨M,0,1,1⟩
  let r : State := ⟨M,0,0,1⟩
  let s : State := ⟨M,0,2*M,1⟩
  let t : State := ⟨M,0,M+2,1⟩
  let u : State := ⟨M,0,M+2,0⟩
  let v : State := ⟨M,0,M+2,2*M⟩
  let w : State := ⟨M,0,M+2,M+2⟩
  have wf : (m - 2 : Nat) + 2 = m := by omega
  have w₁ : Step m start p := by
    apply Step.move start .A (2*M)
    · exact good_start (by omega)
    · simp [Good,InBounds,start,put,M] <;> omega
    · simp [Adj,get,start,M]
  have w₂ : Walk m m p q := by
    have h := decSeg m q .A M m (by intro j hj; simp [q,M,Good,InBounds,put] <;> omega)
    have eq : M + (m:Int) = 2*M := by omega
    simpa [p,q,put,eq] using h
  have w₃ : Step m q r := by
    apply Step.move q .C 0 <;> simp [q,M,Good,InBounds,put,get,Adj] <;> omega
  have w₄ : Step m r s := by
    apply Step.move r .C (2*M) <;> simp [r,M,Good,InBounds,put,get,Adj] <;> omega
  have w₅ : Walk m (m-2) s t := by
    have h := decSeg m t .C (M+2) (m-2) (by intro j hj; simp [t,M,Good,InBounds,put] <;> omega)
    have eq : M + 2 + ((m-2:Nat):Int) = 2*M := by dsimp [M]; omega
    simpa [s,t,put,eq] using h
  have w₆ : Step m t u := by
    apply Step.move t .D 0 <;> simp [t,M,Good,InBounds,put,get,Adj] <;> omega
  have w₇ : Step m u v := by
    apply Step.move u .D (2*M) <;> simp [u,M,Good,InBounds,put,get,Adj] <;> omega
  have w₈ : Walk m (m-2) v w := by
    have h := decSeg m w .D (M+2) (m-2) (by intro j hj; simp [w,M,Good,InBounds,put] <;> omega)
    have eq : M + 2 + ((m-2:Nat):Int) = 2*M := by dsimp [M]; omega
    simpa [v,w,put,eq] using h
  have w₉ : Walk m m w (goal m) := by
    have h := incSeg m w .B 0 m (by intro j hj; simp [w,M,Good,InBounds,put] <;> omega)
    simpa [goal,w,put,M] using h
  have h := Walk.cons w₁ (append w₂ (Walk.cons w₃ (Walk.cons w₄ (append w₅
     (Walk.cons w₆ (Walk.cons w₇ (append w₈ w₉)))))))
  have hh : 4*m+1 = (m+((m-2+((m-2+m)+1+1))+1+1))+1 := by omega
  rw [hh]; exact h

theorem witness_exact (m : Nat) (hm : 2 ≤ m) :
    Walk m (4*m+1) start (goal m) ∧ (∀ k, Walk m k start (goal m) → 4*m+1 ≤ k) :=
  ⟨witness_walk m hm, fun _ hw => witness_lower hm hw⟩

#print axioms witness_exact
end Supertokens
