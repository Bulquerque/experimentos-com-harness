import LineFacts
import Area
set_option autoImplicit false
namespace Packing.Graph
open FourPacking
variable {V : Type} {G : Simple V}
theorem cycle_no_extra {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (cl : p.Circular) {q : Atom G} (h : p.Has q) (cap : CapSite G q) : False :=
  no_caps_in_cycle p deg sat cl (i:=(p.idx h).val) (Nat.le_of_lt_succ (p.idx h).isLt)
    (by simpa only [p.idx_ok h] using cap)

noncomputable def cyIndex {n} (p : Line (Axis G) n) (v : Area G p) := p.idx v.property

theorem cy_injective {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (cl : p.Circular) (u v : Area G p) (eq : cyIndex p u=cyIndex p v) : u=v := by
  obtain ⟨u,hu⟩ := u;obtain ⟨v,hv⟩ := v
  have roots : rootOf (G:=G) u = rootOf (G:=G) v :=
    (p.idx_ok hu).symm.trans ((congrArg (fun i : Fin (n+1) => p.pt i.val) eq).trans (p.idx_ok hv))
  apply Subtype.ext
  cases u with
  | inl x =>
    cases v with
    | inl y => exact congrArg Sum.inl roots
    | inr v => exact (cycle_no_extra p deg sat cl hv v.1.property).elim
  | inr u => exact (cycle_no_extra p deg sat cl hu u.1.property).elim

theorem cy_hom {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (short : ShortAtBranches G) (cl : p.Circular)
    {u v : Area G p} (edge : (localDec G p).adj u v) :
    (cycleGraph (n+1)).adj (cyIndex p u) (cyIndex p v) := by
  obtain ⟨u,hu⟩ := u;obtain ⟨v,hv⟩ := v
  apply to_circular_adj p (reduced_degree_at_most_two G deg sat short)
  change (Axis G).adj (p.pt (p.idx hu).val) (p.pt (p.idx hv).val)
  rw [p.idx_ok,p.idx_ok]
  cases u with
  | inl x =>
    cases v with
    | inl y => exact edge
    | inr v => exact (cycle_no_extra p deg sat cl hv v.1.property).elim
  | inr u => exact (cycle_no_extra p deg sat cl hu u.1.property).elim

theorem cycle_local_packing {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (short : ShortAtBranches G) (cl : p.Circular) :
    ∃ c, Packing (localDec G p) c ∧ ∀ q (h : p.Has q), Mark (trimmed G) q →
      c ⟨.inl q,h⟩=1 := by
  obtain ⟨c,pc,pin⟩ := line_cycle_pack p deg sat cl
  refine ⟨c ∘ cyIndex p,packing_pullback _ (cy_hom p deg sat short cl) pc
    (fun u v ne eq => (ne (cy_injective p deg sat cl u v eq)).elim),?_⟩
  intro q h marked;apply pin
  change Mark (trimmed G) (p.pt (p.idx h).val)
  rwa [p.idx_ok]
#print axioms cycle_local_packing
end Packing.Graph
