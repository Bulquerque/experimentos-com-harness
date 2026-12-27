import LiteralTwo
open Bicirculants BiSpectral
namespace BiGraph

variable {n : ℕ} [NeZero n]
inductive Reach {A : Type} (g : Adj A) (x:A) : A → Prop
  | nil : Reach g x x
  | step {y z} : Reach g x y → g y z → Reach g x z
def Connected {A : Type} (g : Adj A) := ∀ x y, Reach g x y
def symmIso {A B : Type} {g: Adj A} {h : Adj B} (I : Iso g h) : Iso h g where
  toF := I.fromF
  fromF := I.toF
  left := I.right
  right := I.left
  edge := by intro a b;rw [I.edge,I.right,I.right]

def compIso {A B C : Type} {g:Adj A} {h:Adj B} {f:Adj C} (I:Iso g h) (J:Iso h f) : Iso g f where
  toF := J.toF ∘ I.toF
  fromF := I.fromF ∘ J.fromF
  left := by intro a; simp [Function.comp,J.left,I.left]
  right := by intro a; simp [Function.comp,I.right,J.right]
  edge := by intro a b;rw [I.edge,J.edge];rfl

def RingPair (s:ZMod n) (x y : P n) := y.1=x.1-s ∨ y.1=x.1+s

def alignPairs (s:ZMod n) : Iso (Two s s (s+s)) (RingPair s) where
  toF := fun x=>(if x.2 then x.1+s else x.1,x.2)
  fromF := fun x=>(if x.2 then x.1-s else x.1,x.2)
  left := by rintro ⟨i,b⟩;cases b <;> simp
  right := by rintro ⟨i,b⟩;cases b <;> simp
  edge := by
    rintro ⟨i,b⟩ ⟨j,c⟩;cases b <;> cases c <;> simp [Two,RingPair]
    all_goals constructor <;> rintro (h|h) <;> first | (left;linear_combination h;done) | (right;linear_combination h;done)

theorem step_dvd (s:ZMod n) (x y:P n) (h : Two s s (s+s) x y) : s ∣ y.1 - x.1 := by
  rcases x with ⟨i,b⟩;cases b <;> rcases h with h|h|h|h <;> subst y <;> simp <;> first | (use -1; ring_nf;done) | (use 1;ring_nf;done) | (use -2;ring_nf;done) | (use 2;ring_nf;done) | (use 0;ring_nf;done)

theorem unit_of_connected (s:ZMod n) (hc:Connected (Two s s (s+s))) : IsUnit s := by
  have h (x:P n) (p : Reach (Two s s (s+s)) ((0:ZMod n),false) x) : s∣x.1 := by
    induction p with
    | nil => exact dvd_zero _
    | step p edge ih =>
      have w := dvd_add (step_dvd s _ _ edge) ih
      simpa using w
  exact isUnit_iff_dvd_one.mpr (h (1,false) (hc _ _))

noncomputable def pairScale (s : (ZMod n)ˣ) : Iso (RingPair (1:ZMod n)) (RingPair (s:ZMod n)) where
  toF := fun x=>((s:ZMod n)*x.1,x.2)
  fromF := fun x=>((s⁻¹: (ZMod n)ˣ)*x.1,x.2)
  left := by rintro ⟨i,b⟩;simp [←mul_assoc]
  right := by rintro ⟨i,b⟩;simp [←mul_assoc]
  edge := by
    intro x y
    simp only [RingPair] 
    constructor
    · rintro (h|h)
      · left;rw [h];ring
      · right;rw [h];ring
    · rintro (h|h)
      · left;have he : (s:ZMod n)*y.1=s*(x.1-1) := by convert h using 1 <;> ring
        exact s.isUnit.mul_left_cancel he
      · right;have he : (s:ZMod n)*y.1=s*(x.1+1) := by convert h using 1 <;> ring
        exact s.isUnit.mul_left_cancel he

def finval (x:ZMod n) : Fin n := ⟨x.val,ZMod.val_lt _⟩
theorem finInject : Function.Injective (finval (n:=n)) := fun _ _ h=>ZMod.val_injective n (congrArg Fin.val h)
theorem plusOne (hn : 3≤n) (x:ZMod n) : finval (x+1)=next (finval x) := by
  haveI : Fact (1<n) := ⟨by omega⟩
  apply Fin.ext;change (x+1).val = _;rw [next_val];change _=if x.val+1<n then x.val+1 else 0
  by_cases h:x.val+1<n
  · rw [if_pos h,ZMod.val_add_of_lt (by simpa only [ZMod.val_one n] using h),ZMod.val_one]
  · rw [if_neg h,ZMod.val_add_of_le (by rw [ZMod.val_one n];omega),ZMod.val_one];have := ZMod.val_lt x;omega
theorem minusOne (hn:3≤n) (x:ZMod n) : finval (x-1)=prev (finval x) := by
  have h:=plusOne hn (x-1);simp at h
  rw [h,prev_next]
noncomputable def cycleCoords (hn:3≤n) : Iso (RingPair (1:ZMod n)) (W n) where
  toF := fun v=>(finval v.1,v.2)
  fromF := fun v=>((v.1.val : ZMod n),v.2)
  left := by rintro ⟨i,b⟩;simp [finval]
  right := by rintro ⟨i,b⟩;simp [finval,ZMod.val_natCast_of_lt i.isLt]
  edge := by
    intro x y;change (_ ∨ _) ↔ finval _=prev (finval _) ∨ finval _=next (finval _)
    rw [←minusOne hn,←plusOne hn,finInject.eq_iff,finInject.eq_iff]

theorem correct_parameters_wreath (hn:3≤n) (a b c:ZMod n) (hc:Connected (Two b c a))
    (p1:c=b ∨ c= -b) (p2:a=b+b ∨ a= -(b+b)) : Nonempty (Iso (Two b c a) (W n)) := by
  have mk (s:ZMod n) (h:Connected (Two s s (s+s))) : Nonempty (Iso (Two s s (s+s)) (W n)) := by
    obtain ⟨v,rfl⟩:=unit_of_connected s h
    exact ⟨compIso (alignPairs (v:ZMod n)) (compIso (symmIso (pairScale v)) (cycleCoords hn))⟩
  rcases p1 with w|w <;> subst c <;> rcases p2 with w|w <;> subst a
  · exact mk _ hc
  · have H:=mk (-b) (by simpa [sign_left,sign_right,neg_add_rev] using hc)
    simpa [sign_left,sign_right,neg_add_rev] using H
  · simpa [sign_right] using mk b (by simpa [sign_right] using hc)
  · have H:=mk (-b) (by simpa [sign_left,sign_right,neg_add_rev] using hc)
    simpa [sign_left,sign_right,neg_add_rev] using H

theorem two_spoke_wreath_iff {p e:ℕ} [NeZero (p^(e+1))] (hp:p.Prime) (hn:3≤p^(e+1))
    (a b c: ZMod (p^(e+1))) (hb:b+b≠0) (hc:c+c≠0) (ha:a≠0) (connected:Connected (Two b c a)) :
    DistanceMagic (p^(e+1)) (Two b c a) ↔ Nonempty (Iso (Two b c a) (W (p^(e+1)))) := by
  constructor
  · intro h;have P:=literal_params hp hb hc ha h;exact correct_parameters_wreath hn a b c connected P.1 P.2
  · rintro ⟨I⟩;exact wreath_implies_magic hn I
#print axioms two_spoke_wreath_iff
end BiGraph
