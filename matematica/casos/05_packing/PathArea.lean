import Area
import LineFacts
set_option autoImplicit false
namespace Packing.Graph
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : Simple V}

private noncomputable def indexSide {n : Nat} (p : Line (Axis G) n) (q : Atom G) : Bool :=
  decide (q≠p.pt 0)

private theorem sideFacts {n : Nat} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    {q : Atom G} (h : p.Has q) (site : CapSite G q) :
    Caps.live (leftFlag p) (rightFlag p) (indexSide p q) = true ∧
    (p.idx h).val = Caps.endAt (n+1) (indexSide p q) := by
  by_cases l : q=p.pt 0
  · have hs : indexSide p q=false := by simp [indexSide,l]
    rw [hs]
    refine ⟨?_,by simpa [Caps.endAt] using p.idx_eq h (Nat.zero_le n) l⟩
    change decide (CapSite G (p.pt 0))=true
    exact decide_eq_true (l ▸ site)
  · have hs : indexSide p q=true := by simp [indexSide,l]
    have cap : CapSite G (p.pt (p.idx h).val) := by rwa [p.idx_ok]
    rcases cap_at_end p deg sat (Nat.le_of_lt_succ (p.idx h).isLt) cap with zero|last
    · exact (l ((p.idx_ok h).symm.trans (congrArg p.pt zero))).elim
    · have ends : q = p.pt n := (p.idx_ok h).symm.trans (congrArg p.pt last)
      have nz : 0<n := by cases n <;> simp_all
      rw [hs]
      exact ⟨decide_eq_true (And.intro nz (ends ▸ site)),by simpa [Caps.endAt] using last⟩

private noncomputable def coordMap {n : Nat} (p : Line (Axis G) n) :
    (v : CapVertex G) → p.Has (rootOf (G:=G) v) → Caps.CV (n+1)
  | .inl _,h => .inl (p.idx h)
  | .inr (q,t),_ => .inr (indexSide p q.val,t)

private noncomputable def embedArea {n : Nat} (p : Line (Axis G) n) (v : Area G p) :=
  coordMap p v.val v.property

private theorem area_inj {n : Nat} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    {u v : Area G p} (e : embedArea p u=embedArea p v) : u=v := by
  obtain ⟨u,hu⟩ := u; obtain ⟨v,hv⟩ := v
  apply Subtype.ext
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      have eq : p.idx hu=p.idx hv := Sum.inl.inj e
      exact congrArg Sum.inl ((p.idx_ok hu).symm.trans
        ((congrArg (fun i : Fin (n+1) => p.pt i.val) eq).trans (p.idx_ok hv)))
    | inr y => contradiction
  | inr x =>
    obtain ⟨q,b⟩ := x
    cases v with
    | inl y => contradiction
    | inr y =>
      obtain ⟨r,c⟩ := y
      have ee : (indexSide p q.val,b)=(indexSide p r.val,c) := Sum.inr.inj e
      have sides := congrArg Prod.fst ee
      have bits := congrArg Prod.snd ee
      have iQ := (sideFacts p deg sat hu q.property).2
      have iR := (sideFacts p deg sat hv r.property).2
      change indexSide p q.val=indexSide p r.val at sides
      have eq : (p.idx hu).val=(p.idx hv).val := iQ.trans ((congrArg (Caps.endAt (n+1)) sides).trans iR.symm)
      have eqQR : q.val=r.val := (p.idx_ok hu).symm.trans ((congrArg p.pt eq).trans (p.idx_ok hv))
      exact congrArg Sum.inr (Prod.ext (Subtype.ext eqQR) bits)

private theorem area_hom {n : Nat} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (short : ShortAtBranches G) (noc : ¬p.Circular)
    {u v : Area G p} (e : (localDec G p).adj u v) :
    (Caps.capAxis (n+1) (leftFlag p) (rightFlag p)).adj (embedArea p u) (embedArea p v) := by
  obtain ⟨u,hu⟩ := u;obtain ⟨v,hv⟩ := v
  cases u with
  | inl q =>
    cases v with
    | inl r =>
      apply to_interval_adj p (reduced_degree_at_most_two G deg sat short) _ noc
      change (Axis G).adj (p.pt (p.idx hu).val) (p.pt (p.idx hv).val)
      rwa [p.idx_ok,p.idx_ok]
    | inr r =>
      obtain ⟨r,b⟩ := r
      change q=r.val at e
      subst q
      exact sideFacts p deg sat hu r.property
  | inr q =>
    obtain ⟨q,b⟩ := q
    cases v with
    | inl r =>
      change r=q.val at e
      subst r; exact sideFacts p deg sat hv q.property
    | inr r =>
      obtain ⟨r,c⟩ := r
      change q=r ∧ b≠c at e
      obtain ⟨rfl,ne⟩ := e
      exact ⟨rfl,ne,(sideFacts p deg sat hu q.property).1⟩

theorem path_local_packing {n} (p : Line (Axis G) n) (deg : Subcubic G) (sat : ZeroSat G)
    (short : ShortAtBranches G) (noc : ¬p.Circular) :
    ∃ c, Packing (localDec G p) c ∧ ∀ q (h:p.Has q), Mark (trimmed G) q → c ⟨.inl q,h⟩=1 := by
  obtain ⟨c,pc,pin⟩ := line_cap_pack p deg sat
  refine ⟨c ∘ embedArea p,packing_pullback _ (area_hom p deg sat short noc) pc
    (fun _ _ ne eq => (ne (area_inj p deg sat eq)).elim),?_⟩
  intro q h mark
  apply pin
  change Mark (trimmed G) (p.pt (p.idx h).val)
  rwa [p.idx_ok]
#print axioms path_local_packing
end Packing.Graph
