import Tiles
set_option autoImplicit false
namespace Caps
open FourPacking
open Packing.Graph (Simple Walk)
abbrev CV (N : Nat) := Fin N ⊕ (Bool × Bool)
def live (L R side : Bool) := if side then R else L
def endAt (N : Nat) (s : Bool) := if s then N-1 else 0
def extraLink (N : Nat) (L R : Bool) (a b : Bool × Bool) : Prop :=
  a.1 = b.1 ∧ a.2 ≠ b.2 ∧ live L R a.1 = true
def capAdj (N : Nat) (L R : Bool) : CV N → CV N → Prop
  | .inl i,.inl j => (pathGraph N).adj i j
  | .inl i,.inr b | .inr b,.inl i => live L R b.1 = true ∧ i.val = endAt N b.1
  | .inr a,.inr b => extraLink N L R a b

def capAxis (N : Nat) (L R : Bool) : Simple (CV N) where
  adj := capAdj N L R
  symm := by
    intro a b e
    cases a with
    | inl i => cases b with
               | inl j => exact (pathGraph N).symm e
               | inr x => exact e
    | inr x => cases b with
               | inl i => exact e
               | inr y => exact ⟨e.1.symm,Ne.symm e.2.1,e.1 ▸ e.2.2⟩
  loopless := by
    intro a
    cases a with
    | inl i => exact (pathGraph N).loopless i
    | inr x => exact fun e => e.2.1 rfl

/-- The length of the terminal segment (excluding the marked initial site). -/
def Tail (d : Nat) (v : Word) (x y : Nat) : Prop :=
  v.length = d ∧ x ≠ y ∧ ∀ a, a=x ∨ a=y → (run B (v ++ [a])).isSome
def Head (d : Nat) (v : Word) (x y : Nat) : Prop :=
  v.length = d+1 ∧ (∃ q, v=q++[1]) ∧ x ≠ y ∧ ∀ a, a=x ∨ a=y → run [] (a::v) = some B

private theorem tail_exists (d : Nat) (hd : 3 ≤ d) : ∃ v x y, Tail d v x y := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases large : 7 ≤ d
    · obtain ⟨v,x,y,len,ne,h⟩ := ih (d-4) (by omega) (by omega)
      refine ⟨B++v,x,y,?_,ne,?_⟩
      · simp [B,len]; omega
      · intro a ha
        rw [List.append_assoc,run_append,show run B B = some B by decide]
        exact h a ha
    · have d4 : d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
      rcases d4 with e|e|e|e <;> subst d
      · refine ⟨[2,1,3],1,2,rfl,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide
      · refine ⟨[2,1,3,1],2,4,rfl,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide
      · refine ⟨[2,1,3,1,2],1,4,rfl,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide
      · refine ⟨[2,1,3,1,2,1],3,4,rfl,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide

private theorem head_exists (d : Nat) (hd : 3 ≤ d) : ∃ v x y, Head d v x y := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases large : 7 ≤ d
    · obtain ⟨v,x,y,len,_,ne,h⟩ := ih (d-4) (by omega) (by omega)
      refine ⟨v++B,x,y,?_,⟨v++[2,1,3],by simp [B,List.append_assoc]⟩,ne,?_⟩
      · simp [B,len]; omega
      · intro a ha
        change run [] ((a::v)++B)=some B
        rw [run_append,h a ha]; decide
    · have d4 : d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
      rcases d4 with e|e|e|e <;> subst d
      · refine ⟨[2,1,3,1],1,4,rfl,⟨[2,1,3],rfl⟩,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide
      · refine ⟨[1,2,1,3,1],3,4,rfl,⟨[1,2,1,3],rfl⟩,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide
      · refine ⟨[1,4,2,1,3,1],2,3,rfl,⟨[1,4,2,1,3],rfl⟩,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide
      · refine ⟨[1,3,1,2,1,3,1],2,4,rfl,⟨[1,3,1,2,1,3],rfl⟩,by decide,?_⟩; intro a h; rcases h with rfl|rfl <;> decide

end Caps
namespace Caps
open FourPacking
def Sep (P : Nat → Prop) := ∀ i j, P i → P j → i<j → i+4≤j

private theorem least_elt {P : Nat → Prop} (ex : ∃ j, P j) :
    ∃ j, P j ∧ ∀ i, P i → j≤i := by
  obtain ⟨J,hJ⟩ := ex
  induction J using Nat.strongRecOn with
  | ind J ih =>
    by_cases hx : ∃ k, k<J ∧ P k
    · obtain ⟨k,hk,hpk⟩ := hx
      exact ih k hk hpk
    · exact ⟨J,hJ,fun i h => by by_cases u : J≤i; exact u; exact (hx ⟨i,by omega,h⟩).elim⟩

private theorem tail_marks (D : Nat) (P : Nat → Prop) (D3 : 3≤D)
    (ext : ∀ i, P i → 4≤i ∧ i+3≤D) (sep : Sep P) :
    ∃ w x y, Tail D w x y ∧ ∀ j (hj : j<w.length), P (j+1) → w[j]=1 := by
  induction D using Nat.strongRecOn generalizing P with
  | ind D ih =>
    by_cases ex : ∃ k, P k
    · obtain ⟨k,pk,least⟩ := least_elt ex
      obtain ⟨lo,hi⟩ := ext k pk
      obtain ⟨b,bl,br,⟨q,bq⟩⟩ := has_block k lo
      let Q := fun j => 0<j ∧ P (k+j)
      have ext' : ∀ i, Q i → 4≤i ∧ i+3≤D-k := by
        intro i h; obtain ⟨pos,pi⟩ := h
        have := sep k (k+i) pk pi (by omega)
        have := (ext (k+i) pi).2
        omega
      have sep' : Sep Q := by
        intro i j pi pj lt
        have := sep (k+i) (k+j) pi.2 pj.2 (by omega)
        omega
      obtain ⟨w,x,y,⟨wl,ne,hr⟩,hm⟩ := ih (D-k) (by omega) Q (by omega) ext' sep'
      refine ⟨b++w,x,y,⟨by simp [bl,wl]; omega,ne,?_⟩,?_⟩
      · intro a ha; rw [List.append_assoc,run_append,br]; exact hr a ha
      · intro j hj pj
        have kj := least (j+1) pj
        by_cases h : j<k
        · have eq : j+1=k := by omega
          subst b
          have : j=q.length := by simp at bl; omega
          subst j
          rw [List.getElem_append_left _ _ (by simp)]
          simp
        · rw [List.getElem_append_right _ _ (by omega)]
          apply hm
          show 0< j-b.length+1 ∧ P (k+(j-b.length+1))
          exact ⟨by omega,by rwa [show k+(j-b.length+1)=j+1 by omega]⟩
          all_goals simp at hj; omega
    · obtain ⟨w,x,y,h⟩ := tail_exists D D3
      exact ⟨w,x,y,h,fun j _ p => (ex ⟨j+1,p⟩).elim⟩

-- Each choice of one vertex at each of the two cap layers produces a valid ordinary word.
def Full (D : Nat) (P : Nat → Prop) (w : Word) (a b c d : Nat) : Prop :=
  w.length=D+1 ∧ a≠b ∧ c≠d ∧
  (∀ x y, x=a ∨ x=b → y=c ∨ y=d → (run [] ((x::w)++[y])).isSome) ∧
  ∀ i (hi : i<w.length), P i → w[i]=1

private theorem splice (D k : Nat) (P : Nat → Prop) (lo : 3≤k) (hi : k+3≤D)
    (left : ∀ i, P i → k≤i)
    (after : ∀ i, P i → k<i → k+4≤i)
    (right : ∀ i, P i → i+3≤D) (sep : Sep P) :
    ∃ w a b c d, Full D P w a b c d := by
  obtain ⟨v,a,b,vl,⟨q,vq⟩,ab,hs⟩ := head_exists k lo
  let Q := fun j => 0<j ∧ P (k+j)
  have ext : ∀ j, Q j → 4≤j ∧ j+3≤D-k := by
    intro j h; obtain ⟨pos,p⟩ := h
    have := after (k+j) p (by omega); have := right (k+j) p
    omega
  have sep' : Sep Q := by
    intro i j pi pj lt
    have := sep (k+i) (k+j) pi.2 pj.2 (by omega)
    omega
  obtain ⟨w,c,d,⟨wl,cd,ws⟩,mk⟩ := tail_marks (D-k) Q (by omega) ext sep'
  refine ⟨v++w,a,b,c,d,by simp [vl,wl];omega,ab,cd,?_,?_⟩
  · intro x y hx hy
    change (run [] (((x::v)++w)++[y])).isSome
    rw [List.append_assoc,run_append,hs x hx]
    exact ws y hy
  · intro i il pi
    have ki := left i pi
    by_cases h : i=k
    · subst i; subst v
      have eq : k=q.length := by simp at vl;omega
      subst k
      rw [List.getElem_append_left _ _ (by simp)]
      simp
    · rw [List.getElem_append_right _ _ (by omega)]
      apply mk
      exact ⟨by omega,by rwa [show k+(i-v.length+1)=i by omega]⟩
      all_goals simp at il; omega

private theorem full_exists (D : Nat) (P : Nat → Prop) (D2 : 2≤D)
    (ext : ∀ i, P i → 3≤i ∧ i+3≤D) (sep : Sep P) :
    ∃ w a b c d, Full D P w a b c d := by
  by_cases ex : ∃ k, P k
  · obtain ⟨k,pk,hk⟩ := least_elt ex
    exact splice D k P (ext k pk).1 (ext k pk).2 hk (fun i p h => sep k i pk p h)
      (fun i p => (ext i p).2) sep
  · have nomark : ∀ i, ¬P i := fun i p => ex ⟨i,p⟩
    by_cases hi : 6≤D
    · exact splice D 3 P (by decide) (by omega) (by intro i p; exact (nomark i p).elim)
        (by intro i p; exact (nomark i p).elim) (by intro i p; exact (nomark i p).elim) sep
    · have disj : D=2 ∨ D=3 ∨ D=4 ∨ D=5 := by omega
      rcases disj with h|h|h|h <;> subst D
      · refine ⟨[1,4,1],2,3,2,3,rfl,by decide,by decide,?_,fun i _ p => (nomark i p).elim⟩
        intro x y hx hy; rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide
      · refine ⟨[1,2,1,3],3,4,2,4,rfl,by decide,by decide,?_,fun i _ p => (nomark i p).elim⟩
        intro x y hx hy; rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide
      · refine ⟨[1,2,1,3,1],3,4,2,4,rfl,by decide,by decide,?_,fun i _ p => (nomark i p).elim⟩
        intro x y hx hy; rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide
      · refine ⟨[1,2,1,3,1,2],3,4,1,4,rfl,by decide,by decide,?_,fun i _ p => (nomark i p).elim⟩
        intro x y hx hy; rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide
end Caps
namespace Caps
open FourPacking
open Packing.Graph (Walk)
def level {N : Nat} : CV N → Nat
  | .inl i => i.val + 1
  | .inr (s,_) => if s then N+1 else 0

theorem level_step {N : Nat} {L R : Bool} {u v : CV N} (e : (capAxis N L R).adj u v) :
    level u ≤ level v + 1 ∧ level v ≤ level u + 1 := by
  cases u with
  | inl i =>
    cases v with
    | inl j => rcases e with h|h <;> simp only [level] <;> omega
    | inr y =>
      obtain ⟨s,b⟩ := y; cases s <;> simp [capAxis,capAdj,endAt,level] at e ⊢ <;> omega
  | inr x =>
    obtain ⟨s,b⟩ := x
    cases v with
    | inl j => cases s <;> simp [capAxis,capAdj,endAt,level] at e ⊢ <;> omega
    | inr y =>
      obtain ⟨r,c⟩ := y
      have eq : s=r := e.1
      subst r; simp [level]

theorem level_walk {N : Nat} {L R : Bool} {u v : CV N} {n : Nat} (h : Walk (capAxis N L R) n u v) :
    level u ≤ level v+n ∧ level v ≤ level u+n := by
  induction h with
  | nil => omega
  | cons e _ ih => have := level_step e;omega

def pick (a b : Nat) (k : Bool) := if k then b else a
theorem pick_eq (a b : Nat) (k : Bool) : pick a b k=a ∨ pick a b k=b := by
  cases k <;> simp [pick]

def col (w : Word) (a b c d : Nat) : CV w.length → Nat
  | .inl i => w[i.val]
  | .inr (s,h) => if s then pick c d h else pick a b h
def accepts {N : Nat} (l r : Bool) : CV N → Prop
  | .inl _ => True
  | .inr (s,h) => (if s then r else l) = h

theorem common_choices {N : Nat} (u v : CV N) (ne : level u ≠ level v) :
    ∃ l r, accepts l r u ∧ accepts l r v := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact ⟨false,false,trivial,trivial⟩
    | inr x => exact ⟨x.2,x.2,trivial,by cases x;simp [accepts]⟩
  | inr x =>
    cases v with
    | inl j => exact ⟨x.2,x.2,by cases x;simp [accepts],trivial⟩
    | inr y =>
      obtain ⟨s,b⟩ := x; obtain ⟨t,c⟩ := y
      cases s <;> cases t <;> simp [level,accepts] at ne ⊢
      all_goals first | exact ⟨b,c,rfl,rfl⟩ | exact ⟨c,b,rfl,rfl⟩

theorem level_lt (w : Word) (a b : Nat) (v : CV w.length) :
    level v < ((a::w)++[b]).length := by
  cases v with
  | inl i => simp [level]; have := i.isLt;omega
  | inr x => rcases x with ⟨s,b⟩;cases s <;> simp [level]

theorem eval_row (w : Word) (a b c d : Nat) (l r : Bool) (v : CV w.length)
    (ok : accepts l r v) :
    ((pick a b l::w)++[pick c d r])[level v]'(level_lt ..) = col w a b c d v := by
  cases v with
  | inl i =>
    simp only [level,col,List.cons_append,List.getElem_cons_succ,List.getElem_append_left _ _ i.isLt]
  | inr x =>
    obtain ⟨s,k⟩ := x
    cases s <;> simp only [accepts,Bool.false_eq_true,if_false,if_true] at ok
    · subst l;simp [level,col]
    · subst r;simp [level,col]

theorem same_level_color {w : Word} {a b c d : Nat} (ab : a≠b) (cd : c≠d)
    {u v : CV w.length} (lev : level u = level v)
    (eq : col w a b c d u=col w a b c d v) : u=v := by
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp only [level] at lev
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr y =>
      obtain ⟨s,k⟩ := y; cases s <;> simp [level] at lev <;> have := i.isLt <;> omega
  | inr x =>
    obtain ⟨s,k⟩ := x
    cases v with
    | inl j =>
      cases s <;> simp [level] at lev <;> have := j.isLt <;> omega
    | inr y =>
      obtain ⟨t,j⟩ := y
      cases s <;> cases t <;> cases k <;> cases j <;> simp_all [level,col,pick]

theorem full_packing {D : Nat} {P : Nat → Prop} {w : Word} {a b c d : Nat}
    (f : Full D P w a b c d) : Packing.Graph.Packing (capAxis w.length true true) (col w a b c d) := by
  obtain ⟨_,ab,cd,hr,_⟩ := f
  have SS (l r : Bool) : Spaced ((pick a b l::w)++[pick c d r]) := by
    have h := hr _ _ (pick_eq a b l) (pick_eq c d r)
    generalize hh : run [] ((pick a b l :: w) ++ [pick c d r]) = o at h
    cases o with
    | none => contradiction
    | some last =>
      have emp : Spaced [] := by constructor <;> simp
      exact run_sound _ [] last emp hh
  constructor
  · intro u
    have : ∃ l r, accepts l r u := by
      cases u with
      | inl i => exact ⟨false,false,trivial⟩
      | inr x => exact ⟨x.2,x.2,by cases x; simp [accepts]⟩
    obtain ⟨l,r,h⟩ := this
    rw [←eval_row w a b c d l r u h]
    exact (SS l r).1 _ _
  · intro u v n ne eq hw
    have lev : level u ≠ level v := fun h => ne (same_level_color ab cd h eq)
    obtain ⟨l,r,hu,hv⟩ := common_choices u v lev
    have hU := eval_row w a b c d l r u hu
    have hV := eval_row w a b c d l r v hv
    have bounds := level_walk hw
    by_cases h : level u < level v
    · have H := (SS l r).2 (level u) (level v) (level_lt ..) (level_lt ..) h (hU.trans (eq.trans hV.symm))
      rw [hU] at H; omega
    · have H := (SS l r).2 (level v) (level u) (level_lt ..) (level_lt ..) (by omega) (hV.trans (eq.symm.trans hU.symm))
      rw [hV,←eq] at H;omega
end Caps
namespace Caps
open FourPacking
private def pad (b : Bool) : Nat := if b then 0 else 3

private def embed {N M : Nat} (l : Nat) (bound : l+N≤M) : CV N → CV M
  | .inl i => .inl ⟨l+i.val,by have := i.isLt;omega⟩
  | .inr x => .inr x

private theorem embed_injective {N M l : Nat} (bound : l+N≤M) {u v : CV N} (e : embed l bound u=embed l bound v) : u=v := by
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp only [embed,Sum.inl.injEq,Fin.mk.injEq] at e
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr y => contradiction
  | inr x =>
    cases v with
    | inl i => contradiction
    | inr y => exact congrArg Sum.inr (Sum.inr.inj e)

private theorem embed_hom {N M : Nat} {L R : Bool} (pos : 0<N) (len : M=pad L+N+pad R)
    (bound : pad L+N≤M) {u v : CV N} (e : (capAxis N L R).adj u v) :
    (capAxis M true true).adj (embed (pad L) bound u) (embed (pad L) bound v) := by
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      change (pad L+i.val+1=pad L+j.val ∨ pad L+j.val+1=pad L+i.val)
      rcases e with e|e <;> omega
    | inr y =>
      obtain ⟨s,k⟩ := y; cases s <;> cases L <;> cases R <;>
        simp [capAxis,capAdj,embed,endAt,live,pad] at e len ⊢ <;> omega
  | inr x =>
    obtain ⟨s,k⟩ := x
    cases v with
    | inl j =>
      cases s <;> cases L <;> cases R <;>
        simp [capAxis,capAdj,embed,endAt,live,pad] at e len ⊢ <;> omega
    | inr y => exact ⟨e.1,e.2.1,by cases s <;> rfl⟩

/-- Literal four-packing on a finite path with two optional terminal triangles.
The second coordinate distinguishes the two extra vertices of each triangle.
All specified internal sites use color 1; no nonempty-list hypothesis is made. -/
theorem path_caps_packing {N : Nat} (pos : 0<N) (L R : Bool) (P : Fin N → Prop)
    (separate : ∀ i j, P i → P j → i.val<j.val → i.val+4≤j.val)
    (boundL : L=true → ∀ i, P i → 3≤i.val)
    (boundR : R=true → ∀ i, P i → i.val+4≤N)
    (both : L=true → R=true → 3≤N) :
    ∃ C, Packing.Graph.Packing (capAxis N L R) C ∧ ∀ i, P i → C (.inl i)=1 := by
  let M := pad L+N+pad R
  have big : 3≤M := by cases L <;> cases R <;> simp [M,pad] at both ⊢ <;> omega
  let Q := fun t => ∃ i : Fin N, P i ∧ t=pad L+i.val
  have hQ : ∀ t, Q t → 3≤t ∧ t+3≤M-1 := by
    intro t ⟨i,pi,eq⟩
    have nz := i.isLt
    cases L <;> cases R <;> simp [M,pad] at eq boundL boundR ⊢
    all_goals first | have hL := boundL i pi | skip
    all_goals first | have hR := boundR i pi | skip
    all_goals omega
  have sep : Sep Q := by
    intro s t ⟨i,pi,si⟩ ⟨j,pj,tj⟩ lt
    have := separate i j pi pj (by omega)
    omega
  obtain ⟨w,a,b,c,d,f⟩ := full_exists (M-1) Q (by omega) hQ sep
  have len : w.length = M := by have := f.1;omega
  have bd : pad L + N ≤ w.length := by dsimp [M] at len;omega
  let F := embed (pad L) bd
  refine ⟨col w a b c d ∘ F, Packing.Graph.packing_pullback F (fun e => embed_hom pos len bd e) (full_packing f) ?_,?_⟩
  · intro u v uv eq;exact (uv (embed_injective bd eq)).elim
  · intro i pi
    change w[pad L+i.val] = 1
    exact f.2.2.2.2 _ _ ⟨i,pi,rfl⟩
#print axioms path_caps_packing
end Caps
