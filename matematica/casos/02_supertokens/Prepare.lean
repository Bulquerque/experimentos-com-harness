import Serial
set_option autoImplicit false
namespace Supertokens

def plus (m : Nat) (p : Int) := if p=2*(m:Int) then 0 else p+1
def minus (m : Nat) (p : Int) := if p=0 then 2*(m:Int) else p-1
theorem nbhd {m : Nat} (hm : 2≤m) {p : Int} (hp : InBounds m p) :
    InBounds m (plus m p) ∧ InBounds m (minus m p) ∧
    Adj m p (plus m p) ∧ Adj m p (minus m p) ∧ plus m p ≠ minus m p ∧
    plus m p ≠ p ∧ minus m p ≠ p := by
  unfold InBounds at *; unfold plus minus Adj; split <;> split <;> omega
theorem no_loop {m : Nat} (hm : 1≤m) {p : Int} (h : Adj m p p) : False := by
  unfold Adj at h; omega
theorem no_triangle {m : Nat} (hm : 2≤m) {p q r : Int}
    (hp : InBounds m p) (hq : InBounds m q) (hr : InBounds m r)
    (h : Adj m p q) (g : Adj m q r) (f : Adj m r p) : False := by
  unfold InBounds Adj at *; omega

theorem neighbor_avoid {m : Nat} (hm : 2≤m) {p : Int} (hp : InBounds m p) (forbid : Int) :
    ∃ a, InBounds m a ∧ Adj m p a ∧ a≠p ∧ a≠forbid := by
  obtain ⟨b,c,g,h,s,t,u⟩ := nbhd hm hp
  by_cases bad : plus m p=forbid
  · exact ⟨minus m p,c,h,u,by omega⟩
  · exact ⟨plus m p,b,g,t,bad⟩

def Prep (m k : Nat) (P : State → Prop) (x : State) :=
  ∃ y j, Walk m j x y ∧ j ≤ k ∧ Good m y ∧ P y
theorem stay {m k : Nat} {x : State} {P : State → Prop} (hx : Good m x) (h : P x) :
    Prep m k P x := ⟨x,0,Walk.nil _,Nat.zero_le _,hx,h⟩
theorem move1 {m k : Nat} {x y : State} {P : State → Prop}
    (e : Step m x y) (hk : 1≤k) (h : P y) : Prep m k P x := by
  have hg : Good m y := by cases e; assumption
  exact ⟨y,1,Walk.cons e (Walk.nil _),hk,hg,h⟩
theorem move2 {m : Nat} {x y z : State} {P : State → Prop}
    (e : Step m x y) (f : Step m y z) (h : P z) : Prep m 2 P x := by
  have hg : Good m z := by cases f; assumption
  exact ⟨z,2,Walk.cons e (Walk.cons f (Walk.nil _)),by decide,hg,h⟩
theorem double_preps {m : Nat} (hm : 2≤m) {p q r : Int} (hx : Good m ⟨p,p,q,r⟩) :
    Prep m 1 Light ⟨p,p,q,r⟩ ∧ Prep m 2 Loose ⟨p,p,q,r⟩ := by
  have hp : InBounds m p := hx.1
  have hq : InBounds m q := hx.2.2.1
  have hr : InBounds m r := hx.2.2.2.1
  have pq : p≠q := fun h => hx.2.2.2.2.1 ⟨rfl,h⟩
  have pr : p≠r := fun h => hx.2.2.2.2.2.1 ⟨rfl,h⟩
  by_cases qr : q=r
  · subst r
    obtain ⟨a,ha,pa,ap,aq⟩ := neighbor_avoid hm hp q
    let x : State := ⟨p,p,q,q⟩
    let y : State := ⟨a,p,q,q⟩
    have e : Step m x y := by
      apply Step.move x .A a
      · exact hx
      · simp [Good,x,put,InBounds] at * <;> omega
      · exact pa
    have ly : Light y := by simp [Light,y] <;> omega
    refine ⟨move1 e (by decide) ly, ?_⟩
    have existsb : ∃ b, InBounds m b ∧ Adj m q b ∧ b≠q ∧ b≠p ∧ b≠a := by
      by_cases edge : Adj m p q
      · obtain ⟨b,hb,qb,bq,bp⟩ := neighbor_avoid hm hq p
        refine ⟨b,hb,qb,bq,bp,?_⟩
        intro eq; subst b; exact no_triangle hm hp hq ha edge qb (adj_symm pa)
      · obtain ⟨b,hb,qb,bq,ba⟩ := neighbor_avoid hm hq a
        exact ⟨b,hb,qb,bq,by intro eq; subst b; exact edge (adj_symm qb),ba⟩
    obtain ⟨b,hb,qb,bq,bp,ba⟩ := existsb
    let z : State := ⟨a,p,b,q⟩
    have f : Step m y z := by
      apply Step.move y .C b
      · simp [Good,y,InBounds] at * <;> omega
      · simp [Good,y,put,InBounds] at * <;> omega
      · exact qb
    exact move2 e f (by simp [Loose,z] <;> omega)
  · refine ⟨stay hx (by simp [Light]; omega), ?_⟩
    by_cases free : ∃ a, InBounds m a ∧ Adj m p a ∧ a≠p ∧ a≠q ∧ a≠r
    · obtain ⟨a,ha,pa,ap,aq,ar⟩ := free
      have e : Step m ⟨p,p,q,r⟩ ⟨a,p,q,r⟩ := by
        apply Step.move _ .A a
        · exact hx
        · simp [Good,put,InBounds] at * <;> omega
        · exact pa
      exact move1 e (by decide) (by simp [Loose]; omega)
    · have gq : Adj m p q := by
        obtain ⟨a,ha,pa,ap,ar⟩ := neighbor_avoid hm hp r
        by_cases aq : a=q
        · simpa [aq] using pa
        · exact False.elim (free ⟨a,ha,pa,ap,aq,ar⟩)
      have gr : Adj m p r := by
        obtain ⟨a,ha,pa,ap,aq⟩ := neighbor_avoid hm hp q
        by_cases ar : a=r
        · simpa [ar] using pa
        · exact False.elim (free ⟨a,ha,pa,ap,aq,ar⟩)
      obtain ⟨b,hb,qb,bq,bp⟩ := neighbor_avoid hm hq p
      have br : b≠r := by intro eq; subst b; exact no_triangle hm hp hq hr gq qb (adj_symm gr)
      have e : Step m ⟨p,p,q,r⟩ ⟨p,p,b,r⟩ := by
        apply Step.move _ .C b
        · exact hx
        · simp [Good,put,InBounds] at * <;> omega
        · exact qb
      have f : Step m ⟨p,p,b,r⟩ ⟨q,p,b,r⟩ := by
        apply Step.move _ .A q
        · simp [Good,InBounds] at * <;> omega
        · simp [Good,put,InBounds] at * <;> omega
        · exact gq
      exact move2 e f (by simp [Loose]; omega)

inductive Perm where | ab | ac | ad | bc | bd | cd
def perm : Perm → State → State
  | .ab,x => x | .ac,x => ⟨x.a,x.c,x.b,x.d⟩ | .ad,x => ⟨x.a,x.d,x.c,x.b⟩
  | .bc,x => ⟨x.c,x.b,x.a,x.d⟩ | .bd,x => ⟨x.d,x.b,x.c,x.a⟩
  | .cd,x => ⟨x.c,x.d,x.a,x.b⟩
def pt : Perm → Token → Token
  | .ac,.B => .C | .ac,.C => .B | .ad,.B => .D | .ad,.D => .B
  | .bc,.A => .C | .bc,.C => .A | .bd,.A => .D | .bd,.D => .A
  | .cd,.A => .C | .cd,.B => .D | .cd,.C => .A | .cd,.D => .B | _,t => t
theorem perm_inv (p : Perm) (x : State) : perm p (perm p x)=x := by cases p <;> rfl
theorem perm_good {m : Nat} {x : State} (p : Perm) (h : Good m x) : Good m (perm p x) := by
  cases p <;> simp only [perm,Good,InBounds] at * <;> omega
theorem perm_loose {x : State} (p : Perm) (h : Loose x) : Loose (perm p x) := by
  cases p <;> simp only [perm,Loose] at * <;> omega
theorem perm_light {x : State} (p : Perm) (h : Light x) : Light (perm p x) := by
  cases p <;> simp only [perm,Light] at * <;> omega
theorem perm_step {m : Nat} {x y : State} (p : Perm) (e : Step m x y) :
    Step m (perm p x) (perm p y) := by
  cases e with
  | move t v hx hy he =>
    have eq : put (perm p x) (pt p t) v = perm p (put x t v) := by cases p <;> cases t <;> rfl
    have eq' : get (perm p x) (pt p t) = get x t := by cases p <;> cases t <;> rfl
    rw [←eq]
    exact Step.move _ _ v (perm_good p hx) (by rw [eq]; exact perm_good p hy) (by rw [eq']; exact he)

theorem perm_walk {m j : Nat} {x y : State} (p : Perm) (w : Walk m j x y) :
    Walk m j (perm p x) (perm p y) := by
  induction w with
  | nil => exact Walk.nil _
  | cons e _ ih => exact Walk.cons (perm_step p e) ih

theorem all_preps {m : Nat} (hm : 2≤m) {x : State} (hx : Good m x) :
    Prep m 1 Light x ∧ Prep m 2 Loose x := by
  by_cases loose : Loose x
  · exact ⟨stay hx (by unfold Loose at loose; unfold Light; omega), stay hx loose⟩
  · have has : ∃ p : Perm, (perm p x).a=(perm p x).b := by
      by_cases h : x.a=x.b; exact ⟨.ab,h⟩
      by_cases h : x.a=x.c; exact ⟨.ac,h⟩
      by_cases h : x.a=x.d; exact ⟨.ad,h⟩
      by_cases h : x.b=x.c; exact ⟨.bc,h.symm⟩
      by_cases h : x.b=x.d; exact ⟨.bd,h.symm⟩
      refine ⟨.cd,?_⟩; simp only [perm]; unfold Loose at loose; omega
    obtain ⟨p,he⟩ := has
    let y := perm p x
    have eq : y=⟨y.a,y.a,y.c,y.d⟩ := by
      cases e : y with | mk a b c d =>
        change y.a=y.b at he
        rw [e] at he
        simp only at he; subst b; rfl
    have hy : Good m y := perm_good p hx
    have ds := double_preps hm (eq ▸ hy)
    rw [←eq] at ds
    obtain ⟨⟨w,j,hw,hj,hg,hl⟩,⟨z,k,hz,hk,hgz,hlz⟩⟩ := ds
    have eqx : perm p y=x := perm_inv p x
    exact ⟨⟨perm p w,j,eqx ▸ perm_walk p hw,hj,perm_good p hg,perm_light p hl⟩,
           ⟨perm p z,k,eqx ▸ perm_walk p hz,hk,perm_good p hgz,perm_loose p hlz⟩⟩

#print axioms all_preps
end Supertokens
