import Cyclic
set_option autoImplicit false
namespace FourPacking
def total : List Nat → Nat | [] => 0 | n::ns => n+total ns
def Slot : List Nat → Nat → Prop
  | [],_ => False
  | g::gs,i => i+1=g ∨ (g ≤ i ∧ Slot gs (i-g))
def Block (g : Nat) (w : Word) : Prop :=
    w.length=g ∧ run B w=some B ∧ ∃ p, w=p++[1]
theorem has_block (g : Nat) (hg : 4 ≤ g) : ∃ w, Block g w := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases h : 8 ≤ g
    · obtain ⟨w,hl,hr,_end⟩ := ih (g-4) (by omega) (by omega)
      refine ⟨w++B,?_,?_,w++[2,1,3],by simp [B,List.append_assoc]⟩
      · simp [B,hl];omega
      · rw [run_append,hr]; decide
    · have : g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
      rcases this with e|e|e|e <;> subst g
      · exact ⟨B,rfl,by decide,[2,1,3],rfl⟩
      · exact ⟨[4,2,1,3,1],rfl,by decide,[4,2,1,3],rfl⟩
      · exact ⟨[4,1,2,1,3,1],rfl,by decide,[4,1,2,1,3],rfl⟩
      · exact ⟨[2,1,4,2,1,3,1],rfl,by decide,[2,1,4,2,1,3],rfl⟩

theorem has_marked_word (gs : List Nat) (hg : ∀ g ∈ gs, 4 ≤ g) :
    ∃ w : Word, w.length=(total gs) ∧ run B w=some B ∧
      ∀ i (hi : i < w.length), Slot gs i → w[i]=1 := by
  induction gs with
  | nil => exact ⟨[],rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons g gs ih =>
    obtain ⟨v,vl,vr,⟨p,rfl⟩⟩ := has_block g (hg g (by simp))
    obtain ⟨w,wl,wr,marks⟩ := ih (fun a ha => hg a (by simp [ha]))
    refine ⟨(p++[1])++w,?_,?_,?_⟩
    · simp only [List.length_append,total] at vl wl ⊢;omega
    · rw [run_append,vr];exact wr
    · intro i hi hm
      rcases hm with h|⟨h,m⟩
      · have last : i=p.length := by simp at vl;omega
        subst i;rw [List.getElem_append_left _ _ (by simp)]
        simp
      · have hiw : i-(p++[1]).length < w.length := by simp at hi vl ⊢; omega
        calc
          _ = w[i-(p++[1]).length]'hiw := List.getElem_append_right _ _ (by omega)
          _ = 1 := by simpa only [vl] using marks (i-g) (by simpa only [vl] using hiw) m

theorem closed_return_packs (w : Word) (r : run B w=some B) (n : Nat) (len : w.length=n) :
    Packing.Graph.Packing (cycleGraph n) (fun i => w[i.val]'(by rw [len];exact i.isLt)) := by
  subst n
  apply repeated_word_packs_cycle
  apply spaced_suffix (a:=B)
  have empty : Spaced [] := by constructor <;> simp
  have state : Spaced B := run_sound B [] B empty (by decide)
  apply run_sound _ _ B state
  rw [run_append]
  change (run B w).bind _ = _
  rw [r];exact r

/-- Replace each indicated vertex of the ordinary cycle by two independent
vertices, each with the full original neighborhood (one square per mark). -/
abbrev Vertex (gs : List Nat) := {p : Fin (total gs) × Bool // p.2 = true → Slot gs p.1.val}
def squareCycle (gs : List Nat) : Packing.Graph.Simple (Vertex gs) where
  adj x y := (cycleGraph (total gs)).adj x.val.1 y.val.1
  symm := fun e => (cycleGraph (total gs)).symm e
  loopless := fun x => (cycleGraph (total gs)).loopless x.val.1

theorem marked_square_cycles_four_colorable (gs : List Nat) (hg : ∀ g ∈ gs, 4 ≤ g) :
    ∃ c, Packing.Graph.Packing (squareCycle gs) c := by
  obtain ⟨w,wl,wr,marks⟩ := has_marked_word gs hg
  have base := closed_return_packs w wr (total gs) wl
  let col := fun i : Fin (total gs) => w[i.val]'(by rw [wl];exact i.isLt)
  refine ⟨col ∘ (fun x : Vertex gs => x.val.1),
      Packing.Graph.packing_pullback (G:=squareCycle gs) (H:=cycleGraph (total gs)) (fun x : Vertex gs => x.val.1) (fun e => e) base ?_⟩
  intro u v ne eq
  change u.val.1 = v.val.1 at eq
  change w[u.val.1.val] = 1
  apply marks
  cases hu : u.val.2
  · cases hv : v.val.2
    · exact (ne (Subtype.ext (Prod.ext eq (hu.trans hv.symm)))).elim
    · rw [eq];exact v.property hv
  · exact u.property hu
#print axioms has_marked_word
#print axioms marked_square_cycles_four_colorable
end FourPacking
