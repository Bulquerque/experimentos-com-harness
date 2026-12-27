import Core
set_option autoImplicit false
namespace Supertokens

def Loose (x : State) : Prop := x.a≠x.b ∧ x.a≠x.c ∧ x.a≠x.d ∧ x.b≠x.c ∧ x.b≠x.d ∧ x.c≠x.d
def Light (x : State) : Prop := ¬(x.a=x.b ∧ x.c=x.d) ∧ ¬(x.a=x.c ∧ x.b=x.d) ∧ ¬(x.a=x.d ∧ x.b=x.c)
def Free (x : State) : Token → Prop
  | .A => x.b≠x.c ∧ x.b≠x.d ∧ x.c≠x.d
  | .B => x.a≠x.c ∧ x.a≠x.d ∧ x.c≠x.d
  | .C => x.a≠x.b ∧ x.a≠x.d ∧ x.b≠x.d
  | .D => x.a≠x.b ∧ x.a≠x.c ∧ x.b≠x.c

theorem useful {m : Nat} {x y : State} (hx : Good m x) (hl : Light x) (hy : Loose y)
    (hne : x≠y) : ∃ t : Token, Free x t ∧ get x t ≠ get y t := by
  by_cases eqab : x.a = x.b
  · by_cases bad : x.a = y.a
    · refine ⟨.B, ?_, ?_⟩
      · simp only [Free,Good,Light] at *; omega
      · simp only [get,Loose] at *; omega
    · refine ⟨.A, ?_, bad⟩; simp only [Free,Good,Light] at *; omega
  by_cases eqac : x.a = x.c
  · by_cases bad : x.a = y.a
    · refine ⟨.C, ?_, ?_⟩
      · simp only [Free,Good,Light] at *; omega
      · simp only [get,Loose] at *; omega
    · refine ⟨.A, ?_, bad⟩; simp only [Free,Good,Light] at *; omega
  by_cases eqad : x.a = x.d
  · by_cases bad : x.a = y.a
    · refine ⟨.D, ?_, ?_⟩
      · simp only [Free,Good,Light] at *; omega
      · simp only [get,Loose] at *; omega
    · refine ⟨.A, ?_, bad⟩; simp only [Free,Good,Light] at *; omega
  by_cases eqbc : x.b = x.c
  · by_cases bad : x.b = y.b
    · refine ⟨.C, ?_, ?_⟩
      · simp only [Free,Good,Light] at *; omega
      · simp only [get,Loose] at *; omega
    · refine ⟨.B, ?_, bad⟩; simp only [Free,Good,Light] at *; omega
  by_cases eqbd : x.b = x.d
  · by_cases bad : x.b = y.b
    · refine ⟨.D, ?_, ?_⟩
      · simp only [Free,Good,Light] at *; omega
      · simp only [get,Loose] at *; omega
    · refine ⟨.B, ?_, bad⟩; simp only [Free,Good,Light] at *; omega
  by_cases eqcd : x.c = x.d
  · by_cases bad : x.c = y.c
    · refine ⟨.D, ?_, ?_⟩
      · simp only [Free,Good,Light] at *; omega
      · simp only [get,Loose] at *; omega
    · refine ⟨.C, ?_, bad⟩; simp only [Free,Good,Light] at *; omega
  by_cases bada : x.a ≠ y.a
  · exact ⟨.A,by simp [Free, *],bada⟩
  by_cases badb : x.b ≠ y.b
  · exact ⟨.B,by simp [Free, *],badb⟩
  by_cases badc : x.c ≠ y.c
  · exact ⟨.C,by simp [Free, *],badc⟩
  refine ⟨.D,by simp [Free, *],?_⟩
  simp only [get]; intro e; apply hne; cases x; cases y; simp_all

theorem free_put {m : Nat} {x : State} {t : Token} {v : Int} (hx : Good m x)
    (ht : Free x t) (hv : InBounds m v) : Good m (put x t v) ∧ Light (put x t v) := by
  cases t <;> simp only [Free,put,InBounds,Good,Light] at * <;> omega

theorem cd_nonneg {m : Nat} {p q : Int} (hp : InBounds m p) (hq : InBounds m q) :
    0 ≤ cd m p q := by unfold InBounds at *; unfold cd; split <;> split <;> omega

theorem closer {m : Nat} {p q : Int} (hp : InBounds m p) (hq : InBounds m q) (hne : p≠q) :
    ∃ v : Int, InBounds m v ∧ Adj m p v ∧ cd m v q + 1 = cd m p q := by
  unfold InBounds at *
  by_cases f : p<q
  · by_cases short : q-p ≤ 2*(m:Int)+1-(q-p)
    · refine ⟨p+1,by omega, Or.inl rfl, ?_⟩
      unfold cd; repeat' split <;> omega
    · by_cases zero : p=0
      · refine ⟨2*(m:Int),by omega, Or.inr (Or.inr (Or.inl ⟨zero,rfl⟩)), ?_⟩
        unfold cd; repeat' split <;> omega
      · refine ⟨p-1,by omega, Or.inr (Or.inl (by omega)), ?_⟩
        unfold cd; repeat' split <;> omega
  · by_cases short : p-q ≤ 2*(m:Int)+1-(p-q)
    · refine ⟨p-1,by omega, Or.inr (Or.inl (by omega)), ?_⟩
      unfold cd; repeat' split <;> omega
    · by_cases last : p=2*(m:Int)
      · refine ⟨0,by omega, Or.inr (Or.inr (Or.inr ⟨last,rfl⟩)), ?_⟩
        unfold cd; repeat' split <;> omega
      · refine ⟨p+1,by omega, Or.inl rfl, ?_⟩
        unfold cd; repeat' split <;> omega

theorem L_nonneg {m : Nat} {x y : State} (hx : Good m x) (hy : Good m y) : 0≤L m x y := by
  have a := cd_nonneg (bound_get hx .A) (bound_get hy .A)
  have b := cd_nonneg (bound_get hx .B) (bound_get hy .B)
  have c := cd_nonneg (bound_get hx .C) (bound_get hy .C)
  have d := cd_nonneg (bound_get hx .D) (bound_get hy .D)
  simp only [L,get] at *; omega

theorem serialRoute {m : Nat} {x y : State} (hx : Good m x) (hy : Good m y)
    (hl : Light x) (hlo : Loose y) : Walk m (L m x y).toNat x y := by
  generalize hN : (L m x y).toNat = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases heq : x=y
    · subst x; rw [L_self] at hN; subst n; exact Walk.nil _
    · obtain ⟨t,ht,ht'⟩ := useful hx hl hlo heq
      obtain ⟨v,hv,adj,dist⟩ := closer (bound_get hx t) (bound_get hy t) ht'
      obtain ⟨hg,hl'⟩ := free_put hx ht hv
      have d : L m (put x t v) y + 1 = L m x y := by
        cases t <;> simp only [put,get,L] at * <;> omega
      have pos := L_nonneg hg hy
      have cp := Int.toNat_of_nonneg pos
      have cc := Int.toNat_of_nonneg (L_nonneg hx hy)
      have dec : (L m (put x t v) y).toNat < n := by omega
      have w := ih (L m (put x t v) y).toNat dec hg hl' rfl
      have e := Step.move x t v hx hg adj
      have len : n=(L m (put x t v) y).toNat+1 := by omega
      rw [len]; exact Walk.cons e w

#print axioms serialRoute
end Supertokens
