import Marks
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : Simple V}
noncomputable abbrev Axis (G : Simple V) := quotientGraph (trimmed G)
abbrev Atom (G : Simple V) := Image (trimmed G)

/-- Literal port-petal-petal triangle whose port has degree three. -/
structure Petal (G : Simple V) (v x y : V) : Prop where
  branch : Branch G v
  vx : G.adj v x
  xy : G.adj x y
  yv : G.adj y v

theorem Petal.flip {v x y : V} (h : Petal G v x y) : Petal G v y x :=
  ⟨h.branch,G.symm h.yv,G.symm h.xy,G.symm h.vx⟩
theorem Petal.corePort {v x y : V} (h : Petal G v x y) : ¬capExtra G v :=
  fun z => z.1 h.branch
theorem Petal.extra (sat : ZeroSat G) {v x y : V} (h : Petal G v x y) : capExtra G x :=
  ⟨sat h.branch h.vx,v,y,h.branch,h.vx,h.xy,h.yv⟩
theorem Petal.neighbors (sat : ZeroSat G) {v x y z : V} (h : Petal G v x y)
    (e : G.adj x z) : z=v ∨ z=y :=
  twoNeighbors (sat h.branch h.vx) (fun E => G.loopless _ (E ▸ h.yv))
    (G.symm h.vx) h.xy e
theorem Petal.unique (sat : ZeroSat G) {v b x y t : V}
    (h : Petal G v x y) (h' : Petal G b x t) : b=v ∧ t=y := by
  rcases h.neighbors sat (G.symm h'.vx) with E|E
  · subst b; refine ⟨rfl,?_⟩
    rcases h.neighbors sat h'.xy with a|a
    · exact (G.loopless _ (a ▸ h'.yv)).elim
    · exact a
  · exact (sat h.branch (G.symm h.yv) (E ▸ h'.branch)).elim

theorem isPetal {x : V} (h : capExtra G x) : ∃ v y, Petal G v x y := by
  obtain ⟨_,v,y,b,t,u,w⟩ := h
  exact ⟨v,y,b,t,u,w⟩

def CapSite (G : Simple V) (q : Atom G) : Prop :=
  ∃ v : Core G, π (trimmed G) v=q ∧ Branch G v.val ∧ Triangle G v.val

theorem port_singleton {v : Core G} (sat : ZeroSat G) (bv : Branch G v.val)
    {u : Core G} (eq : π (trimmed G) u=π (trimmed G) v) : u=v := by
  by_cases h : u=v
  · exact h
  obtain ⟨b,hb,edge⟩ := near_of_collision (Ne.symm h) eq.symm
  exact (sat bv ((trimmed G).symm edge) (liftBranch hb)).elim

theorem cap_not_mark (sat : ZeroSat G) {q : Atom G} (site : CapSite G q) :
    ¬ Mark (trimmed G) q := by
  obtain ⟨v,rfl,bv,_⟩ := site
  rintro ⟨a,b,ne,aq,bq⟩
  exact ne ((port_singleton sat bv aq).trans (port_singleton sat bv bq).symm)

theorem cap_core_degone (deg : Subcubic G) (sat : ZeroSat G) {v a b : Core G}
    (bv : Branch G v.val) (tr : Triangle G v.val)
    (e : (trimmed G).adj v a) (f : (trimmed G).adj v b) : a=b := by
  obtain ⟨x,y,vx,xy,yv⟩ := tr
  have h : Petal G v.val x y := ⟨bv,vx,xy,yv⟩
  have X := h.extra sat
  have Y := h.flip.extra sat
  have ax : a.val ≠ x := fun eq => a.property (eq ▸ X)
  have ay : a.val ≠ y := fun eq => a.property (eq ▸ Y)
  have bx : b.val ≠ x := fun eq => b.property (eq ▸ X)
  have by' : b.val ≠ y := fun eq => b.property (eq ▸ Y)
  have u : x≠y := fun eq => G.loopless _ (eq ▸ xy)
  rcases deg _ _ _ _ vx (G.symm yv) e u (Ne.symm ax) (Ne.symm ay) _ f with t|t|t
  · exact (bx t).elim
  · exact (by' t).elim
  · exact Subtype.ext t.symm

theorem cap_degone (deg : Subcubic G) (sat : ZeroSat G) {q a b : Atom G}
    (site : CapSite G q) (e : (Axis G).adj q a) (f : (Axis G).adj q b) : a=b := by
  obtain ⟨v,rfl,bv,tr⟩ := site
  have E := transferEdge (G:=trimmed G) rfl (proj_rep a) e
  have F := transferEdge (G:=trimmed G) rfl (proj_rep b) f
  rw [←proj_rep a,←proj_rep b,cap_core_degone deg sat bv tr E F]

theorem cap_noadj (sat : ZeroSat G) {q r : Atom G}
    (site : CapSite G q) (site' : CapSite G r) : ¬(Axis G).adj q r := by
  obtain ⟨v,rfl,bv,_⟩ := site
  obtain ⟨w,rfl,bw,_⟩ := site'
  intro e
  exact sat bv (quotient_adj.mp e : (trimmed G).adj v w) bw

theorem cap_mark_sep (deg : Subcubic G) (sat : ZeroSat G) {q w : Atom G}
    (site : CapSite G q) (mark : Mark (trimmed G) w) {n : Nat}
    (p : Walk (Axis G) n q w) : 3≤n := by
  have ne : q≠w := fun h => cap_not_mark sat site (h ▸ mark)
  obtain ⟨v,rfl,bv,tr⟩ := site
  cases p with
  | nil => exact (ne rfl).elim
  | cons e p =>
    cases p with
    | nil =>
      obtain ⟨a,b,ab,aq,bq⟩ := mark
      exact (ab (cap_core_degone deg sat bv tr (transferEdge rfl aq e) (transferEdge rfl bq e))).elim
    | cons f p =>
      cases p with
      | nil =>
        have bad := branch_next_to_mark mark (Ne.symm ne) f ((Axis G).symm e)
        exact (sat bv (transferEdge rfl (proj_rep _) e : (trimmed G).adj v _) (liftBranch bad)).elim
      | cons => omega

abbrev CapVertex (G : Simple V) := Sum (Atom G) ({q : Atom G // CapSite G q} × Bool)
def decAdj (G : Simple V) : CapVertex G → CapVertex G → Prop
  | .inl q, .inl r => (Axis G).adj q r
  | .inl q, .inr (r,_) => q=r.val
  | .inr (r,_), .inl q => q=r.val
  | .inr (q,b), .inr (r,c) => q=r ∧ b≠c
noncomputable def decorated (G : Simple V) : Simple (CapVertex G) where
  adj := decAdj G
  symm := by
    intro u v; cases u <;> cases v
    · exact (Axis G).symm
    · exact id
    · exact id
    · rename_i u v;cases u;cases v;exact fun h => ⟨h.1.symm,Ne.symm h.2⟩
  loopless := by
    intro u; cases u
    · exact (Axis G).loopless _
    · rename_i v; cases v;exact fun h => h.2 rfl

theorem Petal.ports_neighbors (deg : Subcubic G) (sat : ZeroSat G) {b x y z t : V}
    (h : Petal G b x y) (k : Petal G b z t) : z=x ∨ z=y := by
  by_cases zx : z=x; exact Or.inl zx
  by_cases zy : z=y; exact Or.inr zy
  have xy : x≠y := fun E => G.loopless _ (E ▸ h.xy)
  rcases deg _ _ _ _ h.vx (G.symm h.yv) k.vx xy (Ne.symm zx) (Ne.symm zy) _ (G.symm k.yv) with E|E|E
  · subst t
    rcases h.neighbors sat (G.symm k.xy) with e|e
    · exact (G.loopless _ (e ▸ k.vx)).elim
    · exact Or.inr e
  · subst t
    rcases h.flip.neighbors sat (G.symm k.xy) with e|e
    · exact (G.loopless _ (e ▸ k.vx)).elim
    · exact Or.inl e
  · exact (G.loopless _ (E ▸ k.xy)).elim

noncomputable def favorite (G : Simple V) (v : V) : V :=
  if h : ∃ x y, Petal G v x y then Classical.choose h else v

theorem favorite_pair (deg : Subcubic G) (sat : ZeroSat G) {b x y : V}
    (h : Petal G b x y) : favorite G b=x ∨ favorite G b=y := by
  have ex : ∃ u w, Petal G b u w := ⟨x,y,h⟩
  obtain ⟨w,hh⟩ := Classical.choose_spec ex
  simpa [favorite, ex] using h.ports_neighbors deg sat hh

noncomputable def side (G : Simple V) (v x : V) : Bool :=
  if x=favorite G v then false else true

theorem side_flip (deg : Subcubic G) (sat : ZeroSat G) {b x y : V}
    (h : Petal G b x y) : side G b x ≠ side G b y := by
  have xy : x≠y := fun E => G.loopless _ (E ▸ h.xy)
  rcases favorite_pair deg sat h with f|f
  · simp [side,f,Ne.symm xy]
  · simp [side,f,xy]

noncomputable def owner {G : Simple V} {x : V} (hx : capExtra G x) : V :=
  Classical.choose (isPetal hx)
noncomputable def partner {G : Simple V} {x : V} (hx : capExtra G x) : V :=
  Classical.choose (Classical.choose_spec (isPetal hx))
theorem actual {x : V} (hx : capExtra G x) : Petal G (owner hx) x (partner hx) :=
  Classical.choose_spec (Classical.choose_spec (isPetal hx))

noncomputable def Petal.site {b x y : V} (h : Petal G b x y) :
    {q : Atom G // CapSite G q} :=
  let root : Core G := ⟨b,h.corePort⟩
  ⟨π (trimmed G) root,root,rfl,h.branch,x,y,h.vx,h.xy,h.yv⟩

noncomputable def normalize (G : Simple V) (x : V) : CapVertex G :=
  if hx : capExtra G x then .inr ((actual hx).site,side G (owner hx) x)
  else .inl (π (trimmed G) ⟨x,hx⟩)

theorem norm_core (v : Core G) : normalize G v.val = Sum.inl (π (trimmed G) v) := by
  simp [normalize,v.property]
theorem norm_petal (sat : ZeroSat G) {b x y : V} (h : Petal G b x y) :
    normalize G x = .inr (h.site,side G b x) := by
  have ex := h.extra sat
  have eq := (h.unique sat (actual ex)).1
  unfold normalize
  simp only [dif_pos ex]
  have site_eq : (actual ex).site=h.site := by
    apply Subtype.ext
    change π (trimmed G) (⟨owner ex,_⟩ : Core G)=π (trimmed G) (⟨b,_⟩ : Core G)
    exact congrArg (π (trimmed G)) (Subtype.ext eq)
  rw [site_eq,eq]

theorem normalize_adj (deg : Subcubic G) (sat : ZeroSat G) {x y}
    (e : G.adj x y) : (decorated G).adj (normalize G x) (normalize G y) := by
  by_cases hx : capExtra G x
  · let h := actual hx
    rcases h.neighbors sat e with E|E
    · subst y
      rw [norm_petal sat h, norm_core (⟨owner hx,h.corePort⟩ : Core G)]
      rfl
    · subst y
      rw [norm_petal sat h, norm_petal sat h.flip]
      exact ⟨rfl,side_flip deg sat h⟩
  · by_cases hy : capExtra G y
    · let h := actual hy
      rcases h.neighbors sat (G.symm e) with E|E
      · subst x
        rw [norm_core (⟨owner hy,h.corePort⟩ : Core G),norm_petal sat h]
        rfl
      · exact (hx (E ▸ h.flip.extra sat)).elim
    · rw [norm_core (⟨x,hx⟩ : Core G), norm_core (⟨y,hy⟩ : Core G)]
      exact (quotient_adj (G:=trimmed G) (x:=⟨x,hx⟩) (y:=⟨y,hy⟩)).mpr e

theorem norm_inj_petals (deg : Subcubic G) (sat : ZeroSat G) {x y : V}
    (hx : capExtra G x) (hy : capExtra G y) (E : normalize G x=normalize G y) : x=y := by
  let h := actual hx
  let k := actual hy
  rw [norm_petal sat h, norm_petal sat k] at E
  have hh := Sum.inr.inj E
  have A := congrArg (fun p : {q : Atom G // CapSite G q} × Bool => p.1.val) hh
  have B := congrArg (fun p : {q : Atom G // CapSite G q} × Bool => p.2) hh
  have samePort : owner hx = owner hy := congrArg Subtype.val
    (port_singleton (G:=G) (v:=⟨owner hy,k.corePort⟩) (u:=⟨owner hx,h.corePort⟩)
      sat k.branch A)
  have k' : Petal G (owner hx) y (partner hy) := samePort ▸ k
  rcases h.ports_neighbors deg sat k' with p|p
  · exact p.symm
  · have opposite := side_flip deg sat h
    change side G (owner hx) x = side G (owner hy) y at B
    rw [←samePort,p] at B
    exact (opposite B).elim

/-- Color the original graph from its decorated quotient.  The only
nonsingleton fibers are in the axis, hence exactly the pre-existing marks. -/
theorem restore_all (deg : Subcubic G) (sat : ZeroSat G) {c : CapVertex G → Nat}
    (pc : Packing (decorated G) c)
    (one : ∀ q, Mark (trimmed G) q → c (.inl q)=1) : Packing G (c ∘ normalize G) := by
  apply packing_pullback (normalize G) (normalize_adj deg sat) pc
  intro x y ne e
  by_cases hx : capExtra G x <;> by_cases hy : capExtra G y
  · exact (ne (norm_inj_petals deg sat hx hy e)).elim
  · rw [norm_petal sat (actual hx), norm_core (⟨y,hy⟩ : Core G)] at e
    cases e
  · rw [norm_core (⟨x,hx⟩ : Core G), norm_petal sat (actual hy)] at e
    cases e
  · rw [norm_core (⟨x,hx⟩ : Core G),norm_core (⟨y,hy⟩ : Core G)] at e
    rw [norm_core (⟨x,hx⟩ : Core G)]
    apply one
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun f => ne (congrArg Subtype.val f),rfl,(Sum.inl.inj e).symm⟩

#print axioms cap_degone
#print axioms cap_noadj
#print axioms cap_mark_sep
#print axioms restore_all

end Packing.Graph

