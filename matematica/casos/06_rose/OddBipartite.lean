import Bicirculants
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
open Finset
namespace Bicirculants
variable {n : Nat} [NeZero n]

theorem sum_shift (a : ZMod n) (f : ZMod n → Nat) :
    (∑ i : ZMod n, f (i+a)) = ∑ i : ZMod n, f i := by
  exact Equiv.sum_comp (Equiv.addRight a) f

theorem equal_layer_sums (a b c d : ZMod n) (f : ZMod n × Bool → Nat) (k : Nat)
    (left : ∀ i, f (i+a,true)+f (i+b,true)+f (i+c,true)+f (i+d,true)=k)
    (right : ∀ i, f (i-a,false)+f (i-b,false)+f (i-c,false)+f (i-d,false)=k) :
      (∑ i : ZMod n, f (i,true)) = ∑ i : ZMod n, f (i,false) := by
  have h₁ : (∑ i : ZMod n, (f (i+a,true)+f (i+b,true)+f (i+c,true)+f (i+d,true))) =
      ∑ _ : ZMod n, k := Finset.sum_congr rfl (fun i _ => left i)
  have h₂ : (∑ i : ZMod n, (f (i+(-a),false)+f (i+(-b),false)+f (i+(-c),false)+f (i+(-d),false))) =
      ∑ _ : ZMod n, k := Finset.sum_congr rfl (fun i _ => by simpa only [sub_eq_add_neg] using right i)
  simp only [Finset.sum_add_distrib, sum_shift _ (fun i => f (i,true))] at h₁
  simp only [Finset.sum_add_distrib, sum_shift _ (fun i => f (i,false))] at h₂
  omega

theorem sum_labels (f : ZMod n × Bool → Nat)
    (bd : ∀ v, 1 ≤ f v ∧ f v ≤ 2*n) (inj : Inj f)
    (onto : ∀ x, 1 ≤ x → x ≤ 2*n → ∃ v, f v=x) :
    (∑ i : ZMod n, f (i,true)) + (∑ i : ZMod n, f (i,false)) = ∑ j : Fin (2*n), (j.val+1) := by
  classical
  let g : ZMod n × Bool → Fin (2*n) := fun v => ⟨f v-1, by have := bd v; omega⟩
  have bi : Function.Bijective g := by
    constructor
    · intro v w eq
      apply inj
      have h := congrArg Fin.val eq
      change f v-1=f w-1 at h
      have h₁ := bd v; have h₂ := bd w; omega
    · intro j
      obtain ⟨v,h⟩ := onto (j.val+1) (by omega) (by have := j.isLt; omega)
      exact ⟨v,Fin.ext (by change f v-1=j.val;omega)⟩
  let e := Equiv.ofBijective g bi
  have h := Equiv.sum_comp e (fun j : Fin (2*n) => j.val+1)
  have hg : (fun v : ZMod n × Bool => (e v).val+1) = f := by
    funext v
    change f v-1+1=f v
    have := bd v
    omega
  rw [hg,Fintype.sum_prod_type] at h
  simpa [Fintype.sum_bool,Finset.sum_add_distrib,add_comm] using h

theorem natural_sum_double (n : Nat) :
    2*(∑ j : Fin n, (j.val+1))=n*(n+1) := by
  have eq : (∑ j : Fin n, (j.val+1)) = ∑ i ∈ Finset.range n, (i+1) :=
    Fin.sum_univ_eq_sum_range (fun i : Nat => i+1) n
  rw [eq]
  have h := Finset.sum_range_id_mul_two n
  have hc : (∑ i ∈ Finset.range n, (1:Nat))=n := by simp
  rw [Finset.sum_add_distrib,hc,Nat.mul_add,Nat.mul_comm 2 _,h]
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    ring

theorem odd_label_obstruction (hn : n%2=1) (a b c d : ZMod n)
    (f : ZMod n × Bool → Nat) (k : Nat)
    (bd : ∀ v, 1 ≤ f v ∧ f v ≤ 2*n) (inj : Inj f)
    (onto : ∀ x, 1 ≤ x → x ≤ 2*n → ∃ v, f v=x)
    (left : ∀ i, f (i+a,true)+f (i+b,true)+f (i+c,true)+f (i+d,true)=k)
    (right : ∀ i, f (i-a,false)+f (i-b,false)+f (i-c,false)+f (i-d,false)=k) : False := by
  have h₀ := equal_layer_sums a b c d f k left right
  have h₁ := sum_labels f bd inj onto
  have h₂ := natural_sum_double (2*n)
  have h₃ : 2*((∑ i : ZMod n, f (i,false)) + ∑ i : ZMod n, f (i,false)) = 2*(n*(2*n+1)) := by
    simpa [h₀,←h₁,Nat.mul_assoc] using h₂
  have h₄ : (∑ i : ZMod n, f (i,false)) + ∑ i : ZMod n, f (i,false) = n*(2*n+1) := by omega
  have h₅ : (n*(2*n+1))%2=1 := by
    rw [Nat.mul_mod,hn,show (2*n+1)%2=1 by omega]
  omega

noncomputable def finiteNeighbors {A : Type} [Fintype A] (g : Adj A) (v : A) : Finset A := by
  classical
  exact univ.filter (g v)

theorem four_sum {A : Type} [Fintype A] {g : Adj A} {v a b c d : A}
    (hh : Neighbors g v a b c d) (f : A → Nat) :
    ∑ x ∈ finiteNeighbors g v, f x = f a + f b + f c + f d := by
  classical
  have eq : finiteNeighbors g v = {a,b,c,d} := by
    ext x; simp [finiteNeighbors,hh.exactAt x]
  rw [eq]
  simp [hh.ab,hh.ac,hh.ad,hh.bc,hh.bd,hh.cd,add_assoc]

theorem explicit_neighbor_sum {A : Type} [Fintype A] {g : Adj A} {n : Nat}
    {f : A → Nat} {k : Nat} (m : DMLabel n g f k) {v a b c d : A}
    (hh : Neighbors g v a b c d) : f a + f b + f c + f d = k := by
  obtain ⟨aa,bb,cc,dd,nn,eq⟩ := m.2.2.2 v
  rw [←four_sum hh f, four_sum nn f,eq]

/-- The bipartite obstruction in the odd-orbit case, with literal graph
    neighbor sets and the same labeling definition as the wreath theorem. -/
theorem odd_bipartite_not_magic (hn : n%2=1) (g : Adj (ZMod n × Bool)) (a b c d : ZMod n)
    (left : ∀ i, Neighbors g (i,false) (i+a,true) (i+b,true) (i+c,true) (i+d,true))
    (right : ∀ i, Neighbors g (i,true) (i-a,false) (i-b,false) (i-c,false) (i-d,false)) :
    ¬ DistanceMagic n g := by
  rintro ⟨k,f,m⟩
  exact odd_label_obstruction hn a b c d f k m.1 m.2.1 m.2.2.1
        (fun i => explicit_neighbor_sum m (left i)) (fun i => explicit_neighbor_sum m (right i))

#print axioms odd_bipartite_not_magic
end Bicirculants
