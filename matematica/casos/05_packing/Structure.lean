import Graph
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
variable {V : Type}
def Branch (G : Simple V) (v : V) : Prop :=
  ∃ a b c, G.adj v a ∧ G.adj v b ∧ G.adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
def Subcubic (G : Simple V) : Prop :=
  ∀ v a b c, G.adj v a → G.adj v b → G.adj v c → a ≠ b → a ≠ c → b ≠ c →
    ∀ d, G.adj v d → d = a ∨ d = b ∨ d = c
def ZeroSat (G : Simple V) : Prop :=
  ∀ {v w}, Branch G v → G.adj v w → ¬Branch G w
def Triangle (G : Simple V) (v : V) : Prop :=
  ∃ a b, G.adj v a ∧ G.adj a b ∧ G.adj b v
def Square (G : Simple V) (v : V) : Prop :=
  ∃ a b c, G.adj v a ∧ G.adj a b ∧ G.adj b c ∧ G.adj c v ∧ a ≠ c ∧ v ≠ b
def ShortAtBranches (G : Simple V) := ∀ v, Branch G v → Triangle G v ∨ Square G v

theorem twoNeighbors {G : Simple V} {v a b : V} (hb : ¬Branch G v) (ne : a ≠ b)
    (ha : G.adj v a) (hc : G.adj v b) {x} (hx : G.adj v x) : x = a ∨ x = b := by
  by_cases e : x = a; exact Or.inl e
  by_cases f : x = b; exact Or.inr f
  exact (hb ⟨a,b,x,ha,hc,hx,ne,Ne.symm e,Ne.symm f⟩).elim

theorem square_twin_neighbors {G : Simple V} {v : V} (sat : ZeroSat G)
    (hv : Branch G v) (sq : Square G v) :
    ∃ a c, G.adj v a ∧ G.adj v c ∧ a ≠ c ∧ Twins G a c := by
  obtain ⟨a,b,c,va,ab,bc,cv,ac,vb⟩ := sq
  refine ⟨a,c,va,G.symm cv,ac,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rcases twoNeighbors (sat hv va) vb (G.symm va) ab h with e|e
    · exact e ▸ cv
    · exact e ▸ G.symm bc
  · rcases twoNeighbors (sat hv (G.symm cv)) vb cv (G.symm bc) h with e|e
    · exact e ▸ G.symm va
    · exact e ▸ ab

def capExtra (G : Simple V) (x : V) : Prop :=
  ¬Branch G x ∧ ∃ v y, Branch G v ∧ G.adj v x ∧ G.adj x y ∧ G.adj y v
abbrev Core (G : Simple V) := {x : V // ¬capExtra G x}
def trimmed (G : Simple V) : Simple (Core G) :=
  ⟨fun x y => G.adj x.val y.val, fun h => G.symm h, fun x => G.loopless x.val⟩
theorem liftBranch {G : Simple V} {v : Core G} (h : Branch (trimmed G) v) : Branch G v.val := by
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩ := h
  exact ⟨a.val,b.val,c.val,va,vb,vc,fun e => ab (Subtype.ext e),
    fun e => ac (Subtype.ext e),fun e => bc (Subtype.ext e)⟩
theorem neighbors_survive {G : Simple V} {v : Core G} (deg : Subcubic G)
    (h : Branch (trimmed G) v) {u : V} (vu : G.adj v.val u) : ¬capExtra G u := by
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩ := h
  rcases deg v.val a.val b.val c.val va vb vc (fun e => ab (Subtype.ext e))
    (fun e => ac (Subtype.ext e)) (fun e => bc (Subtype.ext e)) u vu with e|e|e
  · exact e ▸ a.property
  · exact e ▸ b.property
  · exact e ▸ c.property

theorem core_twin_pair {G : Simple V} (deg : Subcubic G) (sat : ZeroSat G) (short : ShortAtBranches G)
    {v : Core G} (h : Branch (trimmed G) v) :
    ∃ a c, (trimmed G).adj v a ∧ (trimmed G).adj v c ∧ a ≠ c ∧ Twins (trimmed G) a c := by
  have hv := liftBranch h
  rcases short v.val hv with tr|sq
  · obtain ⟨x,y,vx,xy,yv⟩ := tr
    exact (neighbors_survive deg h vx ⟨sat hv vx,v.val,y,hv,vx,xy,yv⟩).elim
  · obtain ⟨x,y,vx,vy,xy,tw⟩ := square_twin_neighbors sat hv sq
    exact ⟨⟨x,neighbors_survive deg h vx⟩,⟨y,neighbors_survive deg h vy⟩,
      vx,vy,fun e => xy (congrArg Subtype.val e),fun z => tw z.val⟩

theorem trimmed_subcubic {G : Simple V} (deg : Subcubic G) : Subcubic (trimmed G) := by
  intro v a b c va vb vc ab ac bc d vd
  rcases deg v.val a.val b.val c.val va vb vc (fun e => ab (Subtype.ext e))
    (fun e => ac (Subtype.ext e)) (fun e => bc (Subtype.ext e)) d.val vd with e|e|e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Or.inl (Subtype.ext e))
  · exact Or.inr (Or.inr (Subtype.ext e))
theorem trimmed_zeroSat {G : Simple V} (sat : ZeroSat G) : ZeroSat (trimmed G) := by
  intro v w bv vw bw
  exact sat (liftBranch bv) vw (liftBranch bw)
#print axioms core_twin_pair
end Packing.Graph
