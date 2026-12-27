import EvenSpokes
import Bicirculants

/- Literal finite cyclic presentations with two spokes, not classification modulo
   an assumed spectral property. False = rim, true = hub. -/
open Bicirculants BiSpectral Finset
namespace BiGraph
abbrev P (n:ℕ) := ZMod n × Bool
variable {n:ℕ} [NeZero n]
def Two (b c a:ZMod n) (x y:P n) : Prop :=
  match x with
  | (i,false) => y=(i-b,false) ∨ y=(i+b,false) ∨ y=(i,true) ∨ y=(i-a,true)
  | (i,true) => y=(i,false) ∨ y=(i+a,false) ∨ y=(i-c,true) ∨ y=(i+c,true)

theorem nmU (b c a i:ZMod n) (bb:b+b≠0) (a0:a≠0) :
    Neighbors (Two b c a) (i,false) (i-b,false) (i+b,false) (i,true) (i-a,true) := by
  constructor
  · intro q;have H:=congrArg Prod.fst q; dsimp at H
    apply bb; linear_combination -H
  · simp
  · simp
  · simp
  · simp
  · intro q;have H:=congrArg Prod.fst q;dsimp at H;apply a0;linear_combination H
  · intro y;rfl

theorem nmV (b c a i:ZMod n) (cc:c+c≠0) (a0:a≠0) :
    Neighbors (Two b c a) (i,true) (i,false) (i+a,false) (i-c,true) (i+c,true) := by
  constructor
  · intro q;have H:=congrArg Prod.fst q;dsimp at H;apply a0;linear_combination -H
  · simp
  · simp
  · simp
  · simp
  · intro q;have H:=congrArg Prod.fst q;dsimp at H;apply cc;linear_combination -H
  · intro y;rfl

theorem sum_neighbors_literal {A : Type} {g : Adj A} {x a b c d : A} {n k:ℕ} {f : A → ℕ}
    (hv : DMLabel n g f k) (n1:Neighbors g x a b c d) : f a+f b+f c+f d=k := by
  classical
  obtain ⟨i,j,l,m,n2,h⟩ := hv.2.2.2 x
  have s : ({a,b,c,d}:Finset A) = {i,j,l,m} := by
    ext t;simp only [Finset.mem_insert,Finset.mem_singleton];rw [←n1.exactAt,←n2.exactAt]
  have e := congrArg (fun s: Finset A=>∑ t ∈ s, f t) s
  simp [n1.ab,n1.ac,n1.ad,n1.bc,n1.bd,n1.cd,n2.ab,n2.ac,n2.ad,n2.bc,n2.bd,n2.cd] at e
  omega

theorem literal_params {p e:ℕ} [NeZero (p^(e+1))] (hp:p.Prime)
    {b c a : ZMod (p^(e+1))} (hb:b+b≠0) (hc:c+c≠0) (ha:a≠0)
    (magic : DistanceMagic (p^(e+1)) (Two b c a)) :
    (c=b ∨ c= -b) ∧ (a=b+b ∨ a= -(b+b)) := by
  obtain ⟨k,f,law⟩:=magic
  let u := fun i:ZMod (p^(e+1)) => (4:ℚ)*f (i,false)-k
  let v := fun i:ZMod (p^(e+1)) => (4:ℚ)*f (i,true)-k
  have inj (s:Bool) : Function.Injective (fun i : ZMod (p^(e+1))=>(4:ℚ)*f (i,s)-k) := by
    intro x y h; dsimp at h
    have h1 : (f (x,s):ℚ) = f (y,s) := by linarith
    exact congrArg Prod.fst (law.2.1 _ _ (by exact_mod_cast h1))
  apply all_prime_power_param_necessity hp (inj false) (inj true) ha
  constructor
  · intro i
    have H := sum_neighbors_literal law (nmU b c a i hb ha)
    have h : (f (i-b,false):ℚ) + f (i+b,false)+ f (i,true)+f (i-a,true)=k := by exact_mod_cast H
    dsimp [u,v];linarith
  · intro i
    have H := sum_neighbors_literal law (nmV b c a i hc ha)
    have h : (f (i,false):ℚ) + f (i+a,false)+ f (i-c,true)+f (i+c,true)=k := by exact_mod_cast H
    dsimp [u,v];linarith

/- Twin u_i / v_(i-s); the labeling is in [1,2n], and each such pair
   sums to 2n+1. No modular division by a potentially nonunit step. -/
noncomputable def pairLabel (s:ZMod n) (v:P n) : ℕ :=
  if v.2 then 2*n - (v.1+s).val else v.1.val+1

theorem pairSum (s i : ZMod n) : pairLabel s (i,false)+pairLabel s (i-s,true)=2*n+1 := by
  simp [pairLabel];have:=ZMod.val_lt i;omega

theorem pairMagic (s:ZMod n) (hs:s+s≠0) :
    DMLabel n (Two s s (s+s)) (pairLabel s) (4*n+2) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨i,b⟩;have:=ZMod.val_lt i;have:=ZMod.val_lt (i+s)
    cases b <;> simp [pairLabel] <;> omega
  · rintro ⟨i,b⟩ ⟨j,t⟩ h
    have:=ZMod.val_lt i;have:=ZMod.val_lt j;have:=ZMod.val_lt (i+s);have:=ZMod.val_lt (j+s)
    cases b <;> cases t <;> simp [pairLabel] at h ⊢ <;> try omega
    · exact ZMod.val_injective n h
    · apply add_right_cancel (b:=s);apply ZMod.val_injective n;omega
  · intro x h1 h2;by_cases h:x≤n
    · let j:ZMod n := (x-1:ℕ)
      refine ⟨(j,false),?_⟩;have hv:j.val=x-1:=ZMod.val_natCast_of_lt (by omega)
      simp [pairLabel,hv];omega
    · let j:ZMod n := (2*n-x:ℕ)
      refine ⟨(j-s,true),?_⟩;have hv:j.val=2*n-x:=ZMod.val_natCast_of_lt (by omega)
      simp [pairLabel,hv];omega
  · rintro ⟨i,t⟩;cases t
    · refine ⟨_,_,_,_,nmU s s (s+s) i hs hs,?_⟩
      have h0 := pairSum s (i-s);have h1:=pairSum s (i+s)
      rw [show i-s-s=i-(s+s) by abel] at h0
      rw [add_sub_cancel_right] at h1
      omega
    · refine ⟨_,_,_,_,nmV s s (s+s) i hs hs,?_⟩
      have h0:=pairSum s i;have h1:=pairSum s (i+(s+s))
      rw [show i+(s+s)-s=i+s by abel] at h1
      omega

theorem sign_left (b c a : ZMod n) : Two (-b) c a = Two b c a := by
  funext x y;apply propext;obtain ⟨i,t⟩:=x;cases t <;> simp [Two,sub_eq_add_neg,or_left_comm,or_comm,or_assoc]
theorem sign_right (b c a : ZMod n) : Two b (-c) a = Two b c a := by
  funext x y;apply propext;obtain ⟨i,t⟩:=x;cases t <;> simp [Two,sub_eq_add_neg,or_left_comm,or_comm,or_assoc]

/-- Exact criterion without assuming a primitive mode, a determinant, a
    bipartite quotient, or the existence of a separating nullspace vector. -/
theorem two_spoke_iff {p e:ℕ} [NeZero (p^(e+1))] (hp:p.Prime)
    {b c a : ZMod (p^(e+1))} (hb:b+b≠0) (hc:c+c≠0) (ha:a≠0) :
    DistanceMagic (p^(e+1)) (Two b c a) ↔
    (c=b ∨ c= -b) ∧ (a=b+b ∨ a= -(b+b)) := by
  refine ⟨literal_params hp hb hc ha,?_⟩
  rintro ⟨h1,h2⟩
  rcases h1 with h1|h1 <;> subst c
  · rcases h2 with h2|h2 <;> subst a
    · exact ⟨_,_,pairMagic b hb⟩
    · have H:=pairMagic (-b) (show -b + -b ≠ 0 by simpa [←neg_add_rev] using hb)
      rw [sign_left,sign_right] at H;simpa [neg_add_rev] using (show DistanceMagic _ _ from ⟨_,_,H⟩)
  · rw [sign_right]
    rcases h2 with h2|h2 <;> subst a
    · exact ⟨_,_,pairMagic b hb⟩
    · have H:=pairMagic (-b) (show -b + -b ≠ 0 by simpa [←neg_add_rev] using hb)
      rw [sign_left,sign_right] at H;simpa [neg_add_rev] using (show DistanceMagic _ _ from ⟨_,_,H⟩)

#print axioms literal_params
#print axioms pairMagic
#print axioms two_spoke_iff
end BiGraph
