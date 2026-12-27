import Presentation
import ThreeInternal
open Bicirculants BiSpectral Finset
namespace BiGraph
variable {e : ℕ}
abbrev triple (b c : ZZ e) := Tab {half e,b,-b} {half e,c,-c} {0}

private theorem diffterm (x i j : ZZ e) :
    i-j ∈ ({half e,x,-x}:Finset (ZZ e)) ↔ j=i+half e ∨ j=i-x ∨ j=i+x := by
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (h|h|h)
    · left; calc
        j=i-half e := by linear_combination -h
        _ = i+half e := by rw [sub_eq_add_neg,hneg]
    · right;left;linear_combination -h
    · right;right;linear_combination -h
  · rintro (h|h|h)
    · left;rw [h];simpa only [sub_add_cancel_left,hneg]
    · right;left;linear_combination -h
    · right;right;linear_combination -h

private theorem triple_list (b c i : ZZ e) (t : Bool) (y : P (N2 e)) :
    triple b c (i,t) y ↔ y=(i+half e,t) ∨ y=(i-(if t then c else b),t) ∨
       y=(i+(if t then c else b),t) ∨ y=(i,!t) := by
  obtain ⟨j,s⟩ := y
  cases t <;> cases s <;> simp only [triple,Tab,diffterm,Finset.mem_singleton,sub_eq_zero] <;> simp [eq_comm]

private theorem triple_neighbors (b c i : ZZ e) (t : Bool)
    (hb:b+b≠0) (hc:c+c≠0) :
    Neighbors (triple b c) (i,t) (i+half e,t)
      (i-(if t then c else b),t) (i+(if t then c else b),t) (i,!t) := by
  let x := if t then c else b
  have xx : x+x ≠ 0 := by cases t <;> simp_all [x]
  have xh : half e ≠ x := fun h => xx (by rw [←h,hadd])
  have nxh : half e ≠ -x := fun h => xx (by have H:=congrArg Neg.neg h; simp only [neg_neg,hneg] at H;rw [←H,hadd])
  constructor
  · intro h; have eq:=congrArg Prod.fst h
    change i+half e=i-x at eq;apply nxh;linear_combination eq
  · intro h; have eq:=congrArg Prod.fst h
    change i+half e=i+x at eq;apply xh;linear_combination eq
  · intro h;have hh:=congrArg Prod.snd h;cases t <;> contradiction
  · intro h;have eq:=congrArg Prod.fst h;change i-x=i+x at eq;apply xx;linear_combination -eq
  · intro h;have hh:=congrArg Prod.snd h;cases t <;> contradiction
  · intro h;have hh:=congrArg Prod.snd h;cases t <;> contradiction
  · exact triple_list b c i t

private theorem odd_step3 {b c : ZZ e} (hn:4≤N2 e) (conn:Connected (triple b c)) :
    b.val%2=1 ∨ c.val%2=1 := by
  by_contra! even
  let mod2 : ZZ e →+* ZMod 2 := ZMod.castHom (by exact dvd_pow_self 2 (by omega : e+1≠0)) (ZMod 2)
  have zero (x:ZZ e) (hx: 2∣x.val) : mod2 x=0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 hx
  have b0 : mod2 b=0 := zero b (Nat.dvd_of_mod_eq_zero (by omega))
  have c0 : mod2 c=0 := zero c (Nat.dvd_of_mod_eq_zero (by omega))
  have h0 : mod2 (half e)=0 := by
    apply zero;rw [hval];apply dvd_pow_self
    intro h;subst e;norm_num [N2] at hn
  have inv {i j : ZZ e} {t s : Bool} (adj : triple b c (i,t) (j,s)) : mod2 j=mod2 i := by
    rcases (triple_list b c i t (j,s)).mp adj with u|u|u|u
    all_goals have fst := congrArg Prod.fst u
    all_goals cases t <;> simp_all
  have stable (z:P (N2 e)) (path : Reach (triple b c) (0,false) z) : mod2 z.1=0 := by
    induction path with
    | nil => exact map_zero _
    | @step x y _ edge ih => exact (inv edge).trans ih
  have contradiction := stable (1,false) (conn _ _)
  change mod2 1 = 0 at contradiction
  rw [map_one] at contradiction; exact one_ne_zero contradiction

theorem triple_impossible {b c : ZZ e} (hn : 4≤N2 e) (hb:b+b≠0) (hc:c+c≠0)
    (conn:Connected (triple b c)) (magic:DistanceMagic (N2 e) (triple b c)) : False := by
  obtain ⟨k,f,law⟩:=magic
  let F := fun (t:Bool) (i:ZZ e) => (4:ℚ)*f (i,t)-k
  have inj (s:Bool) : Function.Injective (F s) := by
    intro x y h; dsimp [F] at h
    have h1 : (f (x,s):ℚ) = f (y,s) := by linarith
    exact congrArg Prod.fst (law.2.1 _ _ (by exact_mod_cast h1))
  have disj (i j:ZZ e) : F false i≠F true j := by
    intro h; dsimp [F] at h
    have h1 : (f (i,false):ℚ) = f (j,true) := by linarith
    have hh := congrArg Prod.snd (law.2.1 _ _ (by exact_mod_cast h1));contradiction
  have row (t : Bool) (i:ZZ e) := sum_neighbors_literal law (triple_neighbors b c i t hb hc)
  apply BiSpectral.Three.no_three_internal hn b c hb hc (odd_step3 hn conn) (F false) (F true)
      (inj false) (inj true) disj
  · intro i
    have h : (f (i+half e,false):ℚ) + f (i-b,false) + f (i+b,false) + f (i,true)=k := by exact_mod_cast row false i
    dsimp [F];linarith
  · intro i
    have h : (f (i+half e,true):ℚ) + f (i-c,true) + f (i+c,true) + f (i,false)=k := by exact_mod_cast row true i
    dsimp [F];linarith

#print axioms triple_impossible
end BiGraph
