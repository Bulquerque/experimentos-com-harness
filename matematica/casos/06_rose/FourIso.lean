import Presentation
import Involution
open Bicirculants BiSpectral Finset
namespace BiGraph
section
variable (h : Nat) [NeZero (2*h)]
abbrev ZZh (h : Nat) := ZMod (2*h)

def sideN (b : Bool) : Nat := if b then 1 else 0
def loVal (h : Nat) (a : ZZh h) := a.val % h
noncomputable def fourTo (x : P (2*h)) : P (2*h) :=
  ((2*loVal h x.1+sideN x.2 : Nat), decide (h≤x.1.val))
noncomputable def fourFrom (y : P (2*h)) : P (2*h) :=
  ((y.1.val/2 + (if y.2 then h else 0) : Nat), decide (y.1.val%2=1))

theorem fourTo_val (hp : 0<h) (x : P (2*h)) :
    (fourTo h x).1.val=2*loVal h x.1+sideN x.2 := by
  have q : loVal h x.1<h := Nat.mod_lt _ hp
  have bit : sideN x.2<2 := by cases x.2 <;> decide
  exact ZMod.val_natCast_of_lt (by omega)

theorem mod_half (x : Nat) (hu : x<2*h) (hp:0<h) :
    x%h+(if h≤x then h else 0)=x := by
  by_cases k : h≤x
  · rw [if_pos k, Nat.mod_eq_sub_mod k, Nat.mod_eq_of_lt (by omega : x-h<h)]
    omega
  · rw [if_neg k,Nat.mod_eq_of_lt (by omega : x<h),Nat.add_zero]

theorem four_left (hp : 0<h) (x : P (2*h)) :
    fourFrom h (fourTo h x) = x := by
  rcases x with ⟨i,b⟩
  have H := fourTo_val h hp (i,b)
  have q : loVal h i<h := Nat.mod_lt _ hp
  have u := ZMod.val_lt i
  have k := mod_half h i.val u hp
  apply Prod.ext
  · change (((fourTo h (i,b)).1.val / 2 + (if decide (h≤i.val) then h else 0) : Nat) : ZZh h) = i
    rw [H]; change (((2 * loVal h i + sideN b) / 2 + (if decide (h ≤ i.val) then h else 0) : Nat) : ZZh h)=i
    have q' : (2*loVal h i+sideN b)/2=loVal h i := by cases b <;> simp [sideN] <;> omega
    rw [q']; unfold loVal
    by_cases hh:h≤i.val
    · simp [hh] at k ⊢
      simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using congrArg (fun m : Nat => (m : ZZh h)) k
    · simp [hh] at k ⊢;rw [k,ZMod.natCast_zmod_val]
  · change decide ((fourTo h (i,b)).1.val%2=1)=b
    rw [H];change decide ((2*loVal h i+sideN b)%2=1)=b
    cases b <;> simp [sideN] <;> omega

theorem four_right (hp : 0<h) (x : P (2*h)) :
    fourTo h (fourFrom h x) = x := by
  rcases x with ⟨i,b⟩
  have u:=ZMod.val_lt i
  let q := i.val/2
  have qh : q<h := by dsimp [q];omega
  have hi : (fourFrom h (i,b)).1.val = q+(if b then h else 0) := by
    apply ZMod.val_natCast_of_lt
    cases b <;> simp <;> omega
  have lo : loVal h (fourFrom h (i,b)).1=q := by
    unfold loVal;rw [hi]
    cases b
    · simpa using Nat.mod_eq_of_lt qh
    · simp only [Bool.true_eq,ite_true]
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt qh]
  apply Prod.ext
  · apply ZMod.val_injective (2*h)
    rw [fourTo_val h hp,lo]
    change 2*q+sideN (decide (i.val%2=1))=i.val
    by_cases parity : i.val % 2 = 1 <;> simp [sideN,q,parity] <;> omega
  · change decide (h≤(fourFrom h (i,b)).1.val)=b
    rw [hi]
    cases b <;> simp <;> omega

theorem half_two (h : Nat) [NeZero (2*h)] :
    (2 : ZZh h) * (h : ZZh h)=0 := by
  change (((2:Nat):ZZh h)*(h:ZZh h))=0
  rw [←Nat.cast_mul]
  exact ZMod.natCast_self (2*h)

theorem fourTo_linear (hp : 0<h) (x : P (2*h)) :
   (fourTo h x).1=2*x.1+(sideN x.2:ZZh h) := by
  rcases x with ⟨i,b⟩
  change ((2 * loVal h i + sideN b : Nat):ZZh h) = 2*i + (sideN b:ZZh h)
  have u:=ZMod.val_lt i
  have k:=mod_half h i.val u hp
  by_cases hh:h≤i.val
  · simp [hh] at k
    have C : (loVal h i : ZZh h)+(h:ZZh h)=i := by
      rw [←Nat.cast_add];change ((i.val%h+h:Nat):ZZh h)=i
      rw [k,ZMod.natCast_zmod_val]
    push_cast
    calc
      2*(loVal h i : ZZh h) + (sideN b : ZZh h) =
          2*((loVal h i : ZZh h)+(h:ZZh h)) + (sideN b : ZZh h) := by rw [mul_add,half_two h,add_zero]
      _ = _ := by rw [C]
  · simp [hh] at k
    have C : (loVal h i : ZZh h)=i := by
      change ((i.val%h:Nat):ZZh h)=i
      rw [k,ZMod.natCast_zmod_val]
    push_cast
    rw [C]

theorem two_torsion (x : ZZh h) (H:2*x=0) : x=0 ∨ x=(h:ZZh h) := by
  have hp : 0<h := by have := NeZero.ne (2*h);omega
  rw [two_mul] at H
  by_cases l : x.val+x.val<2*h
  · left
    have v := congrArg ZMod.val H
    rw [ZMod.val_add_of_lt l,ZMod.val_zero] at v
    exact ZMod.val_injective _ (by rw [ZMod.val_zero];omega)
  · right
    have v := ZMod.val_add_val_of_le (a:=x) (b:=x) (Nat.le_of_not_gt l)
    rw [H,ZMod.val_zero,zero_add] at v
    apply ZMod.val_injective (2*h)
    rw [ZMod.val_natCast_of_lt (by omega : h<2*h)]
    omega

theorem double_not_one (x : ZZh h) : 2*x ≠ 1 := by
  intro H
  let f := ZMod.castHom (m:=2) (n:=2*h) (show 2∣2*h from ⟨h,rfl⟩) (ZMod 2)
  have v:=congrArg f H
  rw [map_mul,map_ofNat,map_one] at v
  rw [show (2:ZMod 2)=0 by decide,zero_mul] at v
  exact zero_ne_one v

theorem cross_normal (x y : ZZh h) :
   x-y∈({0,(h:ZZh h),1,1+(h:ZZh h)} : Finset (ZZh h)) ↔
   2*y+1=2*x-1 ∨ 2*y+1=2*x+1 := by
  rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  have hh := half_two h
  constructor
  · rintro (H|H|H|H)
    · right; linear_combination -2*H
    · right; linear_combination -2*H-hh
    · left; linear_combination -2*H
    · left; linear_combination -2*H-hh
  · rintro (prev|next)
    · have z : 2*(x-y-1)=0 := by linear_combination -prev
      rcases two_torsion h _ z with e|e
      · exact Or.inr (Or.inr (Or.inl (by linear_combination e)))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination e)))
    · have z : 2*(x-y)=0 := by linear_combination -next
      rcases two_torsion h _ z with e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)

theorem ring_pair_symm (x y : P (2*h)) :
    RingPair (1:ZZh h) x y ↔ RingPair (1:ZZh h) y x := by
  simp only [RingPair]
  constructor <;> rintro (e|e)
  · right; linear_combination -e
  · left; linear_combination -e
  · right; linear_combination -e
  · left; linear_combination -e

noncomputable def four_to_ring (hp : 0<h) :
    Iso (Tab ∅ ∅ ({0,(h:ZZh h),1,1+(h:ZZh h)} : Finset (ZZh h)))
        (RingPair (1:ZZh h)) where
  toF := fourTo h
  fromF := fourFrom h
  left := four_left h hp
  right := four_right h hp
  edge := by
    rintro ⟨x,b⟩ ⟨y,c⟩
    cases b <;> cases c
    · have N : ¬ RingPair (1:ZZh h) (fourTo h (x,false)) (fourTo h (y,false)) := by
        intro E
        rcases E with a|a
        · simp [fourTo_linear h hp,sideN] at a
          exact double_not_one h (x-y) (by linear_combination -a)
        · simp [fourTo_linear h hp,sideN] at a
          exact double_not_one h (y-x) (by linear_combination a)
      simp [Tab,N]
    · simpa [Tab,RingPair,fourTo_linear h hp,sideN] using cross_normal h x y
    · rw [ring_pair_symm h]
      simpa [Tab,RingPair,fourTo_linear h hp,sideN] using cross_normal h y x
    · have N : ¬ RingPair (1:ZZh h) (fourTo h (x,true)) (fourTo h (y,true)) := by
        intro E
        rcases E with a|a
        · simp [fourTo_linear h hp,sideN] at a
          exact double_not_one h (x-y) (by linear_combination -a)
        · simp [fourTo_linear h hp,sideN] at a
          exact double_not_one h (y-x) (by linear_combination a)
      simp [Tab,N]

noncomputable def four_to_wreath (hp : 0<h) (hn:3≤2*h) :
    Iso (Tab ∅ ∅ ({0,(h:ZZh h),1,1+(h:ZZh h)} : Finset (ZZh h)))
        (W (2*h)) :=
  compIso (four_to_ring h hp) (cycleCoords hn)

#print axioms four_to_wreath
end
end BiGraph
