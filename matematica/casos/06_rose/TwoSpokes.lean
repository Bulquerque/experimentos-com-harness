import Cyclic
import Sparsity
open scoped BigOperators Polynomial
open Finset Polynomial
namespace BiSpectral
variable {n : ℕ} [NeZero n]
noncomputable def atom (k : ZMod n) : ℚ[X] := X ^ k.val
theorem atom_mul_mod (x y : ZMod n) :
    (X^n-1 : ℚ[X]) ∣ atom x*atom y-atom (x+y) := by
  simpa only [atom,pow_add] using wrap x y

noncomputable def D (b c a : ZMod n) : ℚ[X] :=
  atom (b+c) + atom (b-c) + atom (-b+c) + atom (-b-c)
  - atom (0:ZMod n) - atom (0:ZMod n) - atom a - atom (-a)
theorem Dmod (b c a : ZMod n) : (X^n-1 : ℚ[X]) ∣
    (stencil [b,-b]*stencil [c,-c]-stencil [0,a]*stencil [0,-a]) - D b c a := by
  have E:=dvd_sub
    (dvd_add (dvd_add (dvd_add (atom_mul_mod b c) (atom_mul_mod b (-c))) (atom_mul_mod (-b) c)) (atom_mul_mod (-b) (-c)))
    (atom_mul_mod a (-a))
  convert E using 1
  simp [stencil,D,atom,sub_eq_add_neg]
  ring

theorem atom_low (x : ZMod n) : (atom x).natDegree<n := by
  simp [atom,ZMod.val_lt]
theorem Dlow (b c a : ZMod n) : (D b c a).natDegree<n := by
  unfold D
  have add {P Q : ℚ[X]} (hP:P.natDegree<n) (hQ:Q.natDegree<n) :
      (P+Q).natDegree<n := lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hP hQ)
  have sub {P Q : ℚ[X]} (hP:P.natDegree<n) (hQ:Q.natDegree<n) :
      (P-Q).natDegree<n := lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hP hQ)
  exact sub (sub (sub (sub (add (add (add (atom_low _) (atom_low _)) (atom_low _)) (atom_low _)) (atom_low _)) (atom_low _)) (atom_low _)) (atom_low _)
theorem atom_coeff (s j : ZMod n) : (atom s).coeff j.val = (SparseDet.hit s j : ℚ) := by
  by_cases h:s=j
  · simp [atom,SparseDet.hit,h]
  · have H : j.val ≠ s.val := fun he=>h ((ZMod.val_injective n he).symm)
    simp [atom,SparseDet.hit,h,H,coeff_X_pow]

theorem Dcoeff (b c a j : ZMod n) : (D b c a).coeff j.val =
    (SparseDet.det (0:ZMod n) a (-a) (b+c) (b-c) (-b+c) (-b-c) j : ℤ) := by
  simp only [D,coeff_sub,coeff_add,atom_coeff,SparseDet.det,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

/-- A literal pair of centered neighbor-sum equations for a two-spoke
    bicirculant. No algebraic/determinant hypotheses in this predicate. -/
def TwoSpokeEquations (b c a : ZMod n) (u v : ZMod n→ℚ) : Prop :=
  (∀ i, u (i-b)+u (i+b)+v i+v (i-a)=0) ∧
  (∀ i, u i+u (i+a)+v (i-c)+v (i+c)=0)

theorem cyclotomic_dvd_D {p e : ℕ} [NeZero (p^(e+1))] (hp : p.Prime)
    {b c a : ZMod (p^(e+1))} {u v : ZMod (p^(e+1))→ℚ}
    (hu : Function.Injective u) (he : TwoSpokeEquations b c a u v) :
    cyclotomic (p^(e+1)) ℚ ∣ D b c a := by
  have d := graph_determinant hp [b,-b] [0,a] [0,-a] [c,-c] u v hu
    (fun i=>by simpa [convolution,add_assoc] using he.1 i)
    (fun i=>by simpa [convolution,add_assoc] using he.2 i)
  letI : Fact p.Prime := ⟨hp⟩
  have hM : cyclotomic (p^(e+1)) ℚ ∣ X^(p^(e+1))-1 :=
    ⟨_,(cyclotomic_prime_pow_mul_X_pow_sub_one ℚ p e).symm⟩
  have delta := hM.trans (Dmod b c a)
  convert dvd_sub d delta using 1 <;> ring

theorem three_blocks {p e : ℕ} [NeZero (p^(e+1))] (hp : p.Prime) (h3 : 3≤p)
    {a b c : ZMod (p^(e+1))} {u v : ZMod (p^(e+1))→ℚ}
    (hu : Function.Injective u) (ha : a ≠ 0) (he : TwoSpokeEquations b c a u v) :
    c=b ∨ c= -b := by
  by_contra! hn
  have hpos := pow_pos hp.pos e
  have h3' := Nat.mul_le_mul_left (p^e) h3
  have hlt1 : p^e < p^(e+1) := by rw [pow_succ]; omega
  have hlt2 : 2*p^e < p^(e+1) := by rw [pow_succ]; omega
  let j : ZMod (p^(e+1)) := (p^e:ℕ)
  let k : ZMod (p^(e+1)) := (2*p^e:ℕ)
  have jv : j.val=p^e := ZMod.val_natCast_of_lt hlt1
  have kv : k.val=2*p^e := ZMod.val_natCast_of_lt hlt2
  let F := D b c a
  have hd := cyclotomic_dvd_D hp hu he
  have r1 := repeated_coeff hp (D b c a) (Dlow b c a) hd (j:=0) (i:=1) hpos (by omega)
  have r2 := repeated_coeff hp (D b c a) (Dlow b c a) hd (j:=0) (i:=2) hpos (by omega)
  have e1 : (D b c a).coeff j.val = (D b c a).coeff (0:ZMod (p^(e+1))).val := by simpa [jv] using r1
  have e2 : (D b c a).coeff k.val = (D b c a).coeff (0:ZMod (p^(e+1))).val := by simpa [kv] using r2
  simp only [Dcoeff] at e1 e2
  apply SparseDet.four_mass_obstruction 0 a (-a) (b+c) (b-c) (-b+c) (-b-c) j k ha (neg_ne_zero.mpr ha)
  · intro h;have:=congrArg ZMod.val h; simp [jv] at this;omega
  · intro h;have:=congrArg ZMod.val h; simp [kv] at this;omega
  · intro h;have:=congrArg ZMod.val h;rw [jv,kv] at this;omega
  · intro h; exact hn.2 (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h))
  · exact sub_ne_zero.mpr hn.1.symm
  · intro h; exact hn.1 (by rw [← neg_neg b];exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h))
  · intro h; exact hn.2 (sub_eq_zero.mp h).symm
  · exact_mod_cast e1
  · exact_mod_cast e2
#print axioms cyclotomic_dvd_D
#print axioms three_blocks
end BiSpectral
