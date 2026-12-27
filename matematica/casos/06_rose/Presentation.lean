import Structure
open Bicirculants Finset
namespace BiGraph
variable {n:ℕ} [NeZero n]
def Tab (A B S : Finset (ZMod n)) (x y : P n) : Prop :=
  match x.2, y.2 with
  | false,false => x.1-y.1∈A
  | true,true => x.1-y.1∈B
  | false,true => x.1-y.1∈S
  | true,false => y.1-x.1∈S

def negClosed (A:Finset (ZMod n)) := ∀x∈A, -x∈A

theorem val_double_of_nonzero {x:ZMod n} (hx:x≠0) (hh:x+x=0) : x.val+x.val=n := by
  by_cases h:x.val+x.val<n
  · have eq:=congrArg ZMod.val hh
    rw [ZMod.val_add_of_lt h,ZMod.val_zero] at eq
    exact (hx (ZMod.val_injective n (show x.val=(0:ZMod n).val by rw [ZMod.val_zero];omega))).elim
  · have eq:=ZMod.val_add_val_of_le (Nat.le_of_not_gt h)
    simpa [hh] using eq

theorem self_inv_unique_nonzero {x y:ZMod n} (hx:x≠0) (hy:y≠0)
    (h1:-x=x) (h2:-y=y) : x=y := by
  have a:=val_double_of_nonzero hx (show x+x=0 by linear_combination -h1)
  have b:=val_double_of_nonzero hy (show y+y=0 by linear_combination -h2)
  exact ZMod.val_injective n (by omega)

theorem internal_one {A:Finset (ZMod n)} (hs:negClosed A) (h0:0∉A) (hcard:A.card=1) :
    ∃ h:ZMod n, h≠0 ∧ h+h=0 ∧ A={h} := by
  obtain ⟨h,rfl⟩:=card_eq_one.mp hcard
  have he:-h=h := by simpa using hs h (by simp)
  exact ⟨h,by simpa [ne_comm] using h0,by linear_combination -he,rfl⟩

theorem internal_two {A:Finset (ZMod n)} (hs:negClosed A) (h0:0∉A) (hcard:A.card=2) :
    ∃ b:ZMod n, b+b≠0 ∧ A={b,-b} := by
  obtain ⟨x,y,hn,rfl⟩:=card_eq_two.mp hcard
  have hnx:-x=x ∨ -x=y := by simpa using hs x (by simp)
  have hny:-y=x ∨ -y=y := by simpa using hs y (by simp)
  by_cases h:-x=x
  · rcases hny with hy|hy
    · exfalso; apply hn; rw [←hy] at h ⊢; simpa using h.symm
    · exfalso;apply hn;apply self_inv_unique_nonzero _ _ h hy
      · intro hx;exact h0 (by simp [hx])
      · intro hy';exact h0 (by simp [hy'])
  · have h':-x=y := hnx.resolve_left h
    exact ⟨x,fun e=>h (neg_eq_of_add_eq_zero_right e),by rw [h']⟩

theorem internal_three {A:Finset (ZMod n)} (hs:negClosed A) (h0:0∉A) (hcard:A.card=3) :
    ∃ h b : ZMod n, h≠0 ∧ h+h=0 ∧ b+b≠0 ∧ h≠b ∧ h≠ -b ∧ A={h,b,-b} := by
  have ex : ∃ b∈A, -b≠b := by
    by_contra! h
    obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp hcard
    have hx:x∈A := by simp [eq]
    have hy:y∈A := by simp [eq]
    exact xy (self_inv_unique_nonzero (fun q=>h0 (q ▸ hx)) (fun q=>h0 (q ▸ hy)) (h x hx) (h y hy))
  obtain ⟨b,hb,nb⟩:=ex
  have bn:=hs b hb
  let T:= (A.erase b).erase (-b)
  have ct:T.card=1 := by
    rw [Finset.card_erase_of_mem (by exact mem_erase.mpr ⟨nb,bn⟩),Finset.card_erase_of_mem hb,hcard]
  obtain ⟨h,ht⟩:=card_eq_one.mp ct
  have hh:h∈T := by simp [ht]
  have hn:=mem_erase.mp (show h∈(A.erase b).erase (-b) from hh)
  have hn2:=mem_erase.mp hn.2
  have inv :-h=h := by
    have m:-h∈T := by
      apply mem_erase.mpr;constructor
      · simpa using hn2.1
      · apply mem_erase.mpr;constructor
        · intro H;apply hn.1;rw [←H,neg_neg]
        · exact hs h hn2.2
    simpa [ht] using m
  refine ⟨h,b,fun q=>h0 (q ▸ hn2.2),by linear_combination -inv,
    fun eq=>nb (neg_eq_of_add_eq_zero_right eq),hn2.1,hn.1,?_⟩
  ext i;constructor
  · intro hi;by_cases ib:i=b
    · simp [ib]
    by_cases inb:i= -b
    · simp [inb]
    have m:i∈T:=mem_erase.mpr ⟨inb,mem_erase.mpr ⟨ib,hi⟩⟩
    have it:i=h:=by simpa [ht] using m
    simp [it]
  · simp only [mem_insert,mem_singleton];rintro (rfl|rfl|rfl) <;> first | exact hn2.2 | assumption

theorem norm_two {S : Finset (ZMod n)} (z:0∈S) (h:S.card=2) :
    ∃ a:ZMod n, a≠0 ∧ S={0,a} := by
  obtain ⟨x,y,d,rfl⟩:=card_eq_two.mp h
  simp only [mem_insert,mem_singleton] at z
  rcases z with H|H
  · subst x;exact ⟨y,Ne.symm d,rfl⟩
  · subst y;exact ⟨x,d,Finset.pair_comm _ _⟩
theorem norm_three {S : Finset (ZMod n)} (z:0∈S) (h:S.card=3) :
    ∃ a b:ZMod n, a≠0 ∧ b≠0 ∧ a≠b ∧ S={0,a,b} := by
  have E:=card_eq_two.mp (show (S.erase 0).card=2 by rw [card_erase_of_mem z,h])
  obtain ⟨a,b,neq,hT⟩:=E
  refine ⟨a,b,?_,?_,neq,?_⟩
  · have m:a∈S.erase 0:=by simp [hT]
    exact (mem_erase.mp m).1
  · have m:b∈S.erase 0:=by simp [hT]
    exact (mem_erase.mp m).1
  · rw [←hT,insert_erase z]

theorem tab_two_eq (a b c:ZMod n) : Tab {b,-b} {c,-c} {0,a} = Two b c a := by
  funext x y;apply propext;rcases x with ⟨i,t⟩;rcases y with ⟨j,s⟩
  cases t <;> cases s <;> simp [Tab,Two]
  all_goals constructor <;> rintro (h|h) <;> first | (left;linear_combination h;done) | (left;linear_combination -h;done) | (right;linear_combination h;done) | (right;linear_combination -h;done)

#print axioms internal_three
end BiGraph
