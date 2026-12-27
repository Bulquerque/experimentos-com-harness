import Presentation
import OddBipartite
import FourSpokesEven

open Bicirculants BiSpectral Finset
namespace BiGraph
variable {n:ℕ} [NeZero n]
theorem norm_four {S:Finset (ZMod n)} (z:0∈S) (h:S.card=4) :
    ∃ a b c : ZMod n, a≠0 ∧ b≠0 ∧ c≠0 ∧ a≠b ∧ a≠c ∧ b≠c ∧ S={0,a,b,c} := by
  have E:=card_eq_three.mp (show (S.erase 0).card=3 by rw [card_erase_of_mem z,h])
  obtain ⟨a,b,c,ab,ac,bc,hT⟩:=E
  have az : a≠0 := (mem_erase.mp (show a∈S.erase 0 by simp [hT])).1
  have bz : b≠0 := (mem_erase.mp (show b∈S.erase 0 by simp [hT])).1
  have cz : c≠0 := (mem_erase.mp (show c∈S.erase 0 by simp [hT])).1
  exact ⟨a,b,c,az,bz,cz,ab,ac,bc,by rw [←hT,insert_erase z]⟩

theorem nmFourU {a b c:ZMod n} (az:a≠0) (bz:b≠0) (cz:c≠0) (ab:a≠b) (ac:a≠c) (bc:b≠c) (i:ZMod n) :
    Neighbors (Tab ∅ ∅ {0,a,b,c}) (i,false) (i,true) (i-a,true) (i-b,true) (i-c,true) := by
  constructor
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply az; linear_combination H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply bz; linear_combination H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply cz; linear_combination H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply ab; linear_combination -H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply ac; linear_combination -H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply bc; linear_combination -H
  · rintro ⟨j,v⟩;cases v <;> simp [Tab]
    constructor
    · rintro (h|h|h|h)
      · left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;right; first | (linear_combination h;done) | (linear_combination -h;done)
    · rintro (h|h|h|h)
      · left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;right; first | (linear_combination h;done) | (linear_combination -h;done)

theorem nmFourV {a b c:ZMod n} (az:a≠0) (bz:b≠0) (cz:c≠0) (ab:a≠b) (ac:a≠c) (bc:b≠c) (i:ZMod n) :
    Neighbors (Tab ∅ ∅ {0,a,b,c}) (i,true) (i,false) (i+a,false) (i+b,false) (i+c,false) := by
  constructor
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply az; linear_combination -H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply bz; linear_combination -H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply cz; linear_combination -H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply ab; linear_combination H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply ac; linear_combination H
  · intro q; have H:=congrArg Prod.fst q; dsimp at H; apply bc; linear_combination H
  · rintro ⟨j,v⟩;cases v <;> simp [Tab]
    constructor
    · rintro (h|h|h|h)
      · left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;right; first | (linear_combination h;done) | (linear_combination -h;done)
    · rintro (h|h|h|h)
      · left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;left; first | (linear_combination h;done) | (linear_combination -h;done)
      · right;right;right; first | (linear_combination h;done) | (linear_combination -h;done)

theorem no_four_odd {S:Finset (ZMod n)} (odd:n%2=1) (z:0∈S) (h:S.card=4) :
    ¬ DistanceMagic n (Tab ∅ ∅ S) := by
  obtain ⟨a,b,c,az,bz,cz,ab,ac,bc,rfl⟩:=norm_four z h
  apply odd_bipartite_not_magic odd _ 0 (-a) (-b) (-c)
  · intro i;simpa [sub_eq_add_neg] using nmFourU az bz cz ab ac bc i
  · intro i;simpa using nmFourV az bz cz ab ac bc i

theorem four_criterion {e:ℕ} {S:Finset (ZZ e)} (zero:0∈S) (n4:S.card=4)
    (magic:DistanceMagic (N2 e) (Tab ∅ ∅ S)) :
    ∃ b:ZZ e, b≠0 ∧ b≠half e ∧ S={0,half e,b,b+half e} := by
  classical
  obtain ⟨a,b,c,az,bz,cz,ab,ac,bc,eq⟩:=norm_four zero n4
  obtain ⟨k,f,law⟩:=magic
  let v:=fun i:ZZ e=> (4:ℚ)*f (i,true)-k
  have inj : Function.Injective v := by
    intro x y q;change (4:ℚ)*f (x,true)-k=4*f (y,true)-k at q
    have h : (f (x,true):ℚ) = f (y,true) := by linarith
    exact congrArg Prod.fst (law.2.1 _ _ (by exact_mod_cast h))
  have row (i:ZZ e) : convolution [0,a,b,c] v i=0 := by
    have lm:DMLabel (N2 e) (Tab ∅ ∅ {0,a,b,c}) f k := eq ▸ law
    have H:=sum_neighbors_literal lm (nmFourU az bz cz ab ac bc i)
    have h : (f (i,true):ℚ)+f (i-a,true)+f (i-b,true)+f (i-c,true)=k := by exact_mod_cast H
    simp [convolution,v];linarith
  have inv (x:ZZ e) : x+half e∈S ↔ x∈S := by
    simpa [eq] using four_rays_half_membership [0,a,b,c] v inj row x
  have halfS : half e∈S := by simpa using (inv 0).2 zero
  have cz' : ((S.erase 0).erase (half e)).card=2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hnz e,halfS⟩),card_erase_of_mem zero,n4]
  obtain ⟨t,ht⟩:=card_pos.mp (show 0<((S.erase 0).erase (half e)).card by omega)
  have th := (mem_erase.mp ht).1
  have ht' := mem_erase.mp (mem_erase.mp ht).2
  have tS:=ht'.2
  have t0:=ht'.1
  have tn:t+half e≠0 := by intro H; apply th;have:=congrArg (·+half e) H;simpa [add_assoc,hadd] using this
  have hn:t+half e≠half e := by simpa using t0
  have t':t+half e≠t := by simp [hnz]
  refine ⟨t,t0,th,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact zero
    · exact halfS
    · exact tS
    · exact (inv t).2 tS
  · simp [n4,Finset.card_insert_of_not_mem,(hnz e).symm,t0.symm,th.symm,tn.symm,hn.symm,t'.symm]

theorem scale_half {e:ℕ} (w:(ZZ e)ˣ) : (w:ZZ e)*half e=half e := by
  have az: (w:ZZ e)*half e ≠ 0 := by
    intro H;apply hnz e; apply w.isUnit.mul_left_cancel;simpa using H
  have z:(w:ZZ e)*half e+w*half e=0 := by rw [←mul_add,hadd,mul_zero]
  exact (involution_unique _ z).resolve_left az

noncomputable def scale_four {e:ℕ} (w:(ZZ e)ˣ) : Iso
    (Tab ∅ ∅ ({0,half e,1,1+half e}:Finset (ZZ e)))
    (Tab ∅ ∅ ({0,half e,(w:ZZ e),w+half e}:Finset (ZZ e))) where
  toF := fun x=>((w:ZZ e)*x.1,x.2)
  fromF := fun x=>((w⁻¹:(ZZ e)ˣ)*x.1,x.2)
  left := by rintro ⟨i,b⟩;simp [←mul_assoc]
  right := by rintro ⟨i,b⟩;simp [←mul_assoc]
  edge := by
    rintro ⟨i,b⟩ ⟨j,t⟩;cases b <;> cases t <;> simp only [Tab,Finset.not_mem_empty,iff_self_iff,Finset.mem_insert,Finset.mem_singleton,←mul_sub]
    all_goals
      have f (x:ZZ e) : (x=0 ∨ x=half e ∨ x=1 ∨ x=1+half e) ↔
          w*x=0 ∨ w*x=half e ∨ w*x=w ∨ w*x=w+half e := by
        have h0:=w.isUnit.mul_right_inj (b:=x) (c:=0)
        have hh:=w.isUnit.mul_right_inj (b:=x) (c:=half e)
        have h1:=w.isUnit.mul_right_inj (b:=x) (c:=1)
        have h2:=w.isUnit.mul_right_inj (b:=x) (c:=1+half e)
        simp only [mul_add,mul_zero,scale_half,mul_one] at h0 hh h1 h2
        exact or_congr h0.symm (or_congr hh.symm (or_congr h1.symm h2.symm))
      exact f _

#print axioms no_four_odd
#print axioms four_criterion
#print axioms scale_four
end BiGraph
