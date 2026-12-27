import Phase
set_option autoImplicit false
namespace London

/-- Starting part size and number of turns for a complete (s+2)-partite
target with m vertices per part. The seed is a complete bipartite graph. -/
def seedN : Nat → Nat → Nat
| 0,m => m
| s+1,m => seedN s (need m m)
def rounds : Nat → Nat → Nat
| 0,_ => 0
| s+1,m => m + rounds s (need m m)
abbrev seed (s m : Nat) := partite (Fin 2) (Fin (seedN s m))
theorem need_formula (m n : Nat) : need m n = 2^n*m := by
  induction n with
  | zero => simp [need]
  | succ n ih => simp [need,ih,Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
theorem multipart_forcing (s m : Nat) :
    Can (Has (partite (Fin (2+s)) (Fin m))) (rounds s m) (seed s m) := by
  induction s generalizing m with
  | zero => exact ⟨Emb.id _⟩
  | succ s ih =>
    have h := ih (need m m)
    apply can_seq _ _ _ m _ _ h
    intro V G h';obtain ⟨e⟩ := h'
    exact add_class G (2+s) m (by omega) e

theorem bipartite_triangle_free (n : Nat) : ¬ Has (clique 3) (partite (Fin 2) (Fin n)) := by
  intro ⟨e⟩
  let x := (e.f 0).1; let y := (e.f 1).1; let z := (e.f 2).1
  have a : x ≠ y := e.edge (show (clique 3).adj 0 1 from by change _ ≠ _;decide)
  have b : y ≠ z := e.edge (show (clique 3).adj 1 2 from by change _ ≠ _;decide)
  have c : x ≠ z := e.edge (show (clique 3).adj 0 2 from by change _ ≠ _;decide)
  have ax : x.val≠y.val := fun h => a (Fin.ext h)
  have az : y.val≠z.val := fun h => b (Fin.ext h)
  have bz : x.val≠z.val := fun h => c (Fin.ext h)
  have := x.isLt; have := y.isLt; have := z.isLt;omega
def clique_in_one (r : Nat) : Emb (clique r) (partite (Fin r) (Fin 1)) :=
  ⟨fun x => (x,0),fun h => congrArg Prod.fst h,fun e => e⟩

/-- Every clique of size k>=3 is forced from an explicit finite
triangle-free seed. The current vertex type is Fin 2 × Fin N and it
grows by exactly one fresh Option.none vertex per turn. -/
theorem conjecture_7_2 (k : Nat) (hk : 3≤k) :
    ∃ N T : Nat, (¬ Has (clique 3) (partite (Fin 2) (Fin N))) ∧
      Can (Has (clique k)) T (partite (Fin 2) (Fin N)) := by
  refine ⟨seedN (k-2) 1,rounds (k-2) 1,bipartite_triangle_free _,?_⟩
  apply can_map _ _ _ _ _ (multipart_forcing (k-2) 1)
  intro V G hh
  have e : Has (partite (Fin (2+(k-2))) (Fin 1)) G := hh
  have h : 2+(k-2)=k := by omega
  rw [h] at e
  obtain ⟨e⟩ := e
  exact ⟨(clique_in_one k).trans e⟩

def coreCol : Bool → Fin 4 | false => 0 | true => 1
def leafCol : Bool → Fin 4 | false => 2 | true => 3
theorem cInj : ∀ {x y},coreCol x=coreCol y → x=y := by decide
theorem lInj : ∀ {x y},leafCol x=leafCol y → x=y := by decide
theorem sepCol : ∀ x y,coreCol x ≠ leafCol y := by decide
abbrev Ix (k : Nat) := Bool × Fin k
/-- Both cliques are vertex-disjoint; each of the 2k core vertices is
matched to its own distinct non-core support vertex. M is an actual
matching of the current graph with exactly the 2k specified edges. -/
def TwoSupported (k : Nat) : Goal := fun {V} G =>
  ∃ core leaf : Ix k → V, (∀ {u v}, core u=core v → u=v) ∧
    (∀ {u v}, leaf u=leaf v → u=v) ∧ (∀ u v,core u≠leaf v) ∧
    (∀ b i j,i≠j → G.adj (core (b,i)) (core (b,j))) ∧
    ∃ M : Matching G, ∀ x y, M.rel x y ↔
      (∃ i,x=core i ∧ y=leaf i) ∨ (∃ i,x=leaf i ∧ y=core i)
theorem pair_supported {V : Type} {G : Graph V} (k : Nat) (hk : 2≤k)
    (e : Emb (partite (Fin k) (Fin 4)) G) : TwoSupported k G := by
  let core (x : Ix k) := e.f (x.2,coreCol x.1)
  let leaf (x : Ix k) := e.f (rot x.2,leafCol x.1)
  have ci {u v} (eq : core u=core v) : u=v := by
    have h := e.inj eq
    exact Prod.ext (cInj (congrArg Prod.snd h)) (congrArg Prod.fst h)
  have li {u v} (eq : leaf u=leaf v) : u=v := by
    have h := e.inj eq
    have h' := congrArg back (congrArg Prod.fst h)
    change back (rot u.2) = back (rot v.2) at h'
    rw [(rot_prop hk u.2).2.1,(rot_prop hk v.2).2.1] at h'
    exact Prod.ext (lInj (congrArg Prod.snd h)) h'
  have sep (u v) : core u≠leaf v := fun eq => sepCol _ _ (congrArg Prod.snd (e.inj eq))
  have E (u) : G.adj (core u) (leaf u) := e.edge ((rot_prop hk u.2).1)
  exact ⟨core,leaf,@ci,@li,sep,fun _ _ _ ne => e.edge ne,matching_pairs G core leaf ci li sep E⟩

/-- A stronger unconditioned version of London's Conjecture 7.5:
the premise that a clique is forceable is unnecessary. -/
theorem conjecture_7_5 (k : Nat) (hk : 3≤k) :
    ∃ N T : Nat, (¬Has (clique 3) (partite (Fin 2) (Fin N))) ∧
    Can (TwoSupported k) T (partite (Fin 2) (Fin N)) := by
  refine ⟨seedN (k-2) 4,rounds (k-2) 4,bipartite_triangle_free _,?_⟩
  apply can_map _ _ _ _ _ (multipart_forcing (k-2) 4)
  intro V G hh
  have e : Has (partite (Fin (2+(k-2))) (Fin 4)) G := hh
  have h : 2+(k-2)=k := by omega
  rw [h] at e;obtain ⟨ee⟩ := e
  exact pair_supported k (by omega) ee

theorem milestone_five :
    (¬Has (clique 3) (partite (Fin 2) (Fin 2048))) ∧
     Can (Has (clique 5)) 11 (partite (Fin 2) (Fin 2048)) := by
  refine ⟨bipartite_triangle_free _,?_⟩
  apply can_map _ _ _ _ _ (multipart_forcing 3 1)
  intro V G h;obtain ⟨e⟩ := h;exact ⟨(clique_in_one 5).trans e⟩
#print axioms multipart_forcing
#print axioms conjecture_7_2
#print axioms conjecture_7_5
#print axioms milestone_five
end London
