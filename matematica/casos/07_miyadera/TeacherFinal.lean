import Main
set_option autoImplicit false
namespace M
theorem words_nodup (n : Nat) : (words n).Nodup := by
 induction n with
 | zero => simp [words]
 | succ n ih =>
   change List.Pairwise (·≠·) ((words n).map (true::·) ++ (words n).map (false::·))
   apply List.pairwise_append.mpr
   refine ⟨ih.map _ (by intro a b h eq; exact h (List.cons.inj eq).2),ih.map _ (by intro a b h eq; exact h (List.cons.inj eq).2),?_⟩
   intro a ha b hb
   obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
   obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
   simp
def hit (n : Nat) (g : Fin n→Bool) (w : List Bool) (i : Nat) : Int :=
 if hi:i<n then (if w.getD i false = g ⟨i,hi⟩ then 1 else 0) else 0
def correct (n : Nat) (g : Fin n→Bool) (w : List Bool) := acc n (hit n g w)
def uniformNumerator (n : Nat) (g : Fin n→Bool) :=
 count n (fun w=>if legal w then correct n g w else 0)
theorem count_add (n : Nat) (f g : List Bool→Int) :
 count n (fun w=>f w+g w)=count n f+count n g := by
 induction n generalizing f g with
 | zero => simp [count,words,isum]
 | succ n ih => rw [count_succ,count_succ n f,count_succ n g,ih,ih];omega
theorem exchange (n b : Nat) (g : Fin n→Bool) :
 count n (fun w=>if legal w then acc b (hit n g w) else 0) =
 acc b (fun i=>if hi:i<n then hits n i (g ⟨i,hi⟩) else 0) := by
 induction b with
 | zero => simpa [acc] using count_zero n
 | succ b ih =>
   have eq : (fun w=>if legal w then acc (b+1) (hit n g w) else 0) =
     (fun w=>(if legal w then acc b (hit n g w) else 0) + (if legal w then hit n g w b else 0)) := by
     funext w; cases legal w <;> simp [acc]
   rw [eq,count_add,ih]
   simp only [acc]
   apply congrArg (_+·)
   by_cases hb : b<n
   · simp only [hb,dif_pos,hit,hits,wt_key]
     congr 1;funext w;cases legal w <;> split <;> simp_all
   · simp [hit,hb,count_zero]

theorem literal_total (n : Nat) (g : Fin n→Bool) : uniformNumerator n g = total n g := exchange n n g

theorem teacher_unique (n : Nat) (hn : 9≤n) (ho : n%2=1) :
 0 < count n (fun w=>if legal w then 1 else 0) ∧
 ∀ g : Fin n→Bool, uniformNumerator n g ≤ uniformNumerator n (best n) ∧
     (uniformNumerator n g = uniformNumerator n (best n) ↔ g = best n) := by
 refine ⟨positive_normalizer n hn ho,?_⟩
 intro g; simpa only [literal_total] using one_surplus_unique_optimum n hn ho g
#print axioms words_nodup
#print axioms teacher_unique
end M
