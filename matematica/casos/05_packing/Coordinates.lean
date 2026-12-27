import Marks
set_option autoImplicit false
namespace Packing.Graph
variable {V : Type}
-- An injective numbering into an initial interval of natural numbers:
-- this is finiteness of the carrier, not a structural assumption on the graph.
def FiniteIndex (V : Type) : Prop := ∃ N : Nat, ∃ f : V → Nat,
  (∀ v, f v < N) ∧ ∀ u v, f u = f v → u=v

theorem finite_fin (N : Nat) : FiniteIndex (Fin N) :=
  ⟨N,Fin.val,fun i => i.isLt,fun _ _ e => Fin.ext e⟩

theorem finite_index_sub {W : Type} (F : FiniteIndex V) (f : W → V)
    (inj : ∀ x y, f x=f y → x=y) : FiniteIndex W := by
  obtain ⟨N,idx,bound,injidx⟩ := F
  exact ⟨N,idx ∘ f,fun v => bound (f v),fun u v e => inj u v (injidx _ _ e)⟩

theorem finite_quot_core (G : Simple V) (F : FiniteIndex V) :
    FiniteIndex (Image (trimmed G)) := by
  apply finite_index_sub F (fun q : Image (trimmed G) => (rep q).val)
  intro q q' h
  have H : rep q = rep q' := Subtype.ext h
  rw [← proj_rep q,← proj_rep q',H]

private theorem limited (n N : Nat) (f : Nat → Nat) (bound : ∀ i, i<n → f i < N)
    (inj : ∀ i j, i<n → j<n → f i=f j → i=j) : n≤N := by
  induction n generalizing N f with
  | zero => omega
  | succ n ih =>
    have h0 := bound 0 (by omega)
    let g := fun i => if f (i+1) < f 0 then f (i+1) else f (i+1)-1
    have ne0 : ∀ i, i<n → f (i+1)≠f 0 := by
      intro i hi eq; have E := inj (i+1) 0 (by omega) (by omega) eq;omega
    have bnd : ∀ i, i<n → g i<N-1 := by
      intro i hi
      have b := bound (i+1) (by omega)
      have t := ne0 i hi
      dsimp [g]; split <;> omega
    have jin : ∀ i j, i<n → j<n → g i=g j → i=j := by
      intro i j hi hj eq
      have ti := ne0 i hi
      have tj := ne0 j hj
      have ee : f (i+1) = f (j+1) := by
        dsimp [g] at eq
        split at eq <;> split at eq <;> omega
      have := inj _ _ (by omega) (by omega) ee
      omega
    have := ih (N-1) g bnd jin;omega

-- A simple path with n edges. No adjacency off the index interval is assumed.
structure Line (G : Simple V) (n : Nat) where
  pt : Nat → V
  nodeq : ∀ {i j}, i≤n → j≤n → pt i=pt j → i=j
  step : ∀ {i}, i<n → G.adj (pt i) (pt (i+1))

def Line.Has {G : Simple V} {n} (p : Line G n) (v : V) := ∃ i, i≤n ∧ p.pt i=v

theorem line_bound {G : Simple V} {n N} (p : Line G n) (f : V → Nat)
    (b : ∀ v, f v<N) (inj : ∀ u v, f u=f v → u=v) : n+1≤N := by
  apply limited (n+1) N (f ∘ p.pt) (fun i _ => b _)
  intro i j hi hj eq
  exact p.nodeq (by omega) (by omega) (inj _ _ eq)

def Line.rev {G : Simple V} {n} (p : Line G n) : Line G n where
  pt i := p.pt (n-i)
  nodeq := by
    intro i j hi hj e;have h := p.nodeq (Nat.sub_le ..) (Nat.sub_le ..) e;omega
  step := by
    intro i hi; have r := p.step (i:=n-(i+1)) (by omega)
    have E : n-(i+1)+1=n-i := by omega
    rw [E] at r; exact G.symm r

theorem Line.rev_has {G : Simple V} {n} {p : Line G n} {v} (H : p.Has v) : p.rev.Has v := by
  obtain ⟨i,hi,eq⟩ := H
  exact ⟨n-i,Nat.sub_le ..,by simpa [Line.rev,Nat.sub_sub_self hi] using eq⟩

def Line.cons {G : Simple V} {n} (p : Line G n) {v : V} (outside : ¬p.Has v)
    (edge : G.adj v (p.pt 0)) : Line G (n+1) where
  pt := fun i => match i with | 0 => v | i+1 => p.pt i
  nodeq := by
    intro i j hi hj h;cases i with
    | zero => cases j with
      | zero => rfl
      | succ j => exact False.elim (outside ⟨j,by omega,h.symm⟩)
    | succ i => cases j with
      | zero => exact False.elim (outside ⟨i,by omega,h⟩)
      | succ j => exact congrArg Nat.succ (p.nodeq (by omega) (by omega) h)
  step := by
    intro i hi;cases i with
    | zero => exact edge
    | succ i => exact p.step (by omega)

theorem Line.keep_cons {G : Simple V} {n} {p : Line G n} {v z : V} (hz : p.Has z)
    (hv : ¬p.Has v) (e : G.adj v (p.pt 0)) : (p.cons hv e).Has z := by
  obtain ⟨i,hi,eq⟩ := hz;exact ⟨i+1,by omega,eq⟩

private theorem maximum (N : Nat) (P : Nat → Prop) (p0 : P 0) :
    ∃ k, k≤N ∧ P k ∧ ∀ j, j≤N → P j → j≤k := by
  induction N with
  | zero => exact ⟨0,by omega,p0,fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,by omega,h,fun _ h' _ => h'⟩
    · obtain ⟨k,hk,pk,upper⟩ := ih
      refine ⟨k,by omega,pk,?_⟩
      intro j hj pj
      have ne : j≠n+1 := fun e => h (e ▸ pj)
      exact upper j (by omega) pj

structure Maximal {G : Simple V} {n} (p : Line G n) (z : V) : Prop where
  contains : p.Has z
  longest : ∀ {k}, (q : Line G k) → q.Has z → k≤n

theorem has_maximal (G : Simple V) (F : FiniteIndex V) (z : V) :
    ∃ n, ∃ p : Line G n, Maximal p z := by
  obtain ⟨N,idx,bd,inject⟩ := F
  let q : Line G 0 := ⟨fun _ => z,by intros; omega,by intros;omega⟩
  let P := fun k => ∃ p : Line G k, p.Has z
  obtain ⟨n,_,⟨p,hz⟩,upper⟩ := maximum N P ⟨q,0,by omega,rfl⟩
  refine ⟨n,p,hz,?_⟩
  intro k q' present
  have h := line_bound q' idx bd inject
  exact upper k (by omega) ⟨q',present⟩

theorem first_closed {G : Simple V} {n z} {p : Line G n} (maxi : Maximal p z)
    {v : V} (edge : G.adj (p.pt 0) v) : p.Has v := by
  by_cases h : p.Has v; exact h
  have := maxi.longest (p.cons h (G.symm edge)) (Line.keep_cons maxi.contains h _)
  omega

theorem rev_maximal {G : Simple V} {n z} {p : Line G n} (maxi : Maximal p z) :
    Maximal p.rev z := ⟨Line.rev_has maxi.contains,maxi.longest⟩

theorem last_closed {G : Simple V} {n z} {p : Line G n} (maxi : Maximal p z)
    {v : V} (e : G.adj (p.pt n) v) : p.Has v := by
  have h : G.adj (p.rev.pt 0) v := by simpa [Line.rev] using e
  obtain ⟨i,hi,ei⟩ := first_closed (rev_maximal maxi) h
  exact ⟨n-i,Nat.sub_le ..,ei⟩

theorem interior_neighbors {G : Simple V} (D : ∀ u, ¬Branch G u)
    {n} {p : Line G n} {i} (lo : 0<i) (up : i<n) {v} (e : G.adj (p.pt i) v) :
    v=p.pt (i-1) ∨ v=p.pt (i+1) := by
  have A : G.adj (p.pt (i-1)) (p.pt i) := by
    have eq : i-1+1=i := by omega
    simpa only [eq] using p.step (i:=i-1) (by omega)
  have ne : p.pt (i-1) ≠ p.pt (i+1) := by
    intro eq;have := p.nodeq (by omega) (by omega) eq;omega
  exact twoNeighbors (D _) ne (G.symm A) (p.step up) e

theorem line_closed {G : Simple V} {n z} {p : Line G n} (D : ∀ u, ¬Branch G u)
    (m : Maximal p z) {x y} (atx : p.Has x) (e : G.adj x y) : p.Has y := by
  obtain ⟨i,hi,eq⟩ := atx;subst x
  by_cases zero : i=0
  · subst i;exact first_closed m e
  by_cases last : i=n
  · subst i;exact last_closed m e
  rcases interior_neighbors D (by omega) (by omega) e with u|v
  · exact ⟨i-1,by omega,u.symm⟩
  · exact ⟨i+1,by omega,v.symm⟩

theorem edges_on_line {G : Simple V} {n} (D : ∀ u, ¬Branch G u)
    (p : Line G n) {i j} (hi : i≤n) (hj : j≤n) (e : G.adj (p.pt i) (p.pt j)) :
    i+1=j ∨ j+1=i ∨ (i=0 ∧ j=n) ∨ (j=0 ∧ i=n) := by
  have neq : i≠j := by intro eq;subst j;exact G.loopless _ e
  by_cases inside : 0<i ∧ i<n
  · rcases interior_neighbors D inside.1 inside.2 e with l|r
    · have := p.nodeq hj (by omega) l;omega
    · have := p.nodeq hj (by omega) r;omega
  by_cases inside' : 0<j ∧ j<n
  · rcases interior_neighbors D inside'.1 inside'.2 (G.symm e) with l|r
    · have := p.nodeq hi (by omega) l;omega
    · have := p.nodeq hi (by omega) r;omega
  omega
end Packing.Graph

