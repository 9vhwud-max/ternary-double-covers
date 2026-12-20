import Ternary.ExtraSizeProject

/-! Merging projected and internal lines when a slice is empty. -/
namespace Ternary.Active.Refine.Foot.Extra
open Lower hiding slice
open SmallGrid Chart
variable {d : Nat} {L : List (Box d)} {P : Window d → Nat}
    {M : Fin d → Window d → Nat} {i j : Fin d}

private def merged (M : Fin d → Window d → Nat) (i : Fin d) (a : Cut)
    (j : Fin d) (x : Window d) :=
  if 3 ≤ allAt j (allAt i (M i)) x then traceM M i a j x
  else sectionM M i a j x

private theorem keep (g : Grid L P M) (h : Double L) (i : Fin d) (b : Cut)
    (dom : ∀ x, slice (allAt i (M i)) i b x ≤ slice P i b x)
    (small : census 1 1 (slice P i b) ≤ 43) :
    amount (merged M i b) ≤ capacity (census 1 1 (slice P i b)) := by
  apply local_capacity _ _ (g.restrict i b).bin _ small
  intro j x
  have eq (u : Cut) : allAt j (allAt i (M i)) (put x j u) =
      allAt j (allAt i (M i)) x := by simp only [allAt,sum4,sum3,put_twice]
  by_cases test : 3 ≤ allAt j (allAt i (M i)) x
  · have hh (u) : merged M i b j (put x j u) = traceM M i b j (put x j u) := by
      rw [merged,eq,ite_eq_left test]
    have s : allAt j (merged M i b j) x = allAt j (traceM M i b j) x := by
      simp only [allAt,sum4,sum3,hh]
    rw [s]
    have mono : allAt j (slice (allAt i (M i)) i b) x ≤ allAt j (slice P i b) x :=
      Nat.add_le_add (dom _) (Nat.add_le_add (Nat.add_le_add (dom _) (dom _)) (dom _))
    have := supported g h i b j x
    omega
  have hh (u) : merged M i b j (put x j u) = sectionM M i b j (put x j u) := by
    rw [merged,eq,ite_eq_right test]
  have s : allAt j (merged M i b j) x = allAt j (sectionM M i b j) x := by
    simp only [allAt,sum4,sum3,hh]
  rw [s]; exact (g.restrict i b).marks j x

private theorem twin (M : Fin d → Window d → Nat) (i : Fin d) {a b c v : Cut}
    (perm : ∀ f : Cut → Nat, f a + f b + f c + f v=sum4 f) :
    amount (sectionM M i b) + amount (sectionM M i c) + amount (traceM M i a) ≤
      amount (merged M i b) + amount (merged M i c) := by
  have each (j : Fin d) : census 1 1 (sectionM M i b j) + census 1 1 (sectionM M i c j) +
      census 1 1 (traceM M i a j) ≤
      census 1 1 (merged M i b j) + census 1 1 (merged M i c j) := by
    by_cases e : j=i
    · subst j
      simp [sectionM,traceM,census_const]
    have row (x) : allAt i (sectionM M i b j) x + allAt i (sectionM M i c j) x +
        allAt i (traceM M i a j) x ≤ allAt i (merged M i b j) x + allAt i (merged M i c j) x := by
      have eq (u) : allAt j (allAt i (M i)) (put x i u) =
          allAt j (allAt i (M i)) x := by
        simp only [allAt,sum4,sum3,put_comm _ _ _ _ _ (Ne.symm e),put_twice]
      have aux (w : Cut) :
          allAt i (traceM M i w j) x = allAt i (inside M i j) x := by
        rw [traceM,ite_eq_right e,single]
        simp only [allAt,sum4,sum3,put_twice]
      rw [aux]
      by_cases high : 3 ≤ allAt j (allAt i (M i)) x
      · have m (w u) : merged M i w j (put x i u) = traceM M i w j (put x i u) := by
          rw [merged,eq,ite_eq_left high]
        have z (w) : allAt i (merged M i w j) x = allAt i (traceM M i w j) x := by
          simp only [allAt,sum4,sum3,m]
        have same (u) : inside M i j (put x i u) = M j (put x i u) := by
          rw [inside,eq,ite_eq_left high]
        rw [z,z,aux,aux,sectionM,sectionM,ite_eq_right e,ite_eq_right e,single,single]
        have s := perm (fun u => M j (put x i u))
        simp only [allAt,sum4,sum3,same] at s ⊢; omega
      have m (w u) : merged M i w j (put x i u) = sectionM M i w j (put x i u) := by
        rw [merged,eq,ite_eq_right high]
      have same (u) : inside M i j (put x i u) = 0 := by
        rw [inside,eq,ite_eq_right high]
      simp only [allAt,sum4,sum3,same,m]; omega
    have u := census_mono 1 1 row
    simp only [census_add,average] at u
    omega
  have u := sumI_mono each
  simp only [sumI_add,←amount_sum] at u
  exact u

theorem merge_empty (g : Grid L P M) (h : Double L) (i : Fin d) {a b c v : Cut}
    (perm : ∀ f : Cut → Nat, f a + f b + f c + f v=sum4 f)
    (empty : census 1 1 (slice P i v)=0) (sb : census 1 1 (slice P i b) ≤ 43)
    (sc : census 1 1 (slice P i c) ≤ 43) :
    amount (sectionM M i b) + amount (sectionM M i c) + amount (traceM M i a) ≤
      capacity (census 1 1 (slice P i b)) + capacity (census 1 1 (slice P i c)) := by
  have pair (x) : allAt i (M i) x ≤ P (put x i b) ∧ allAt i (M i) x ≤ P (put x i c) := by
    have z := point_lower (slice P i v) (put x i v)
    rw [empty,slice,axis_put_self,ite_eq_left rfl] at z
    have s : P (put x i a)+P (put x i b)+P (put x i c)+P (put x i v)=allAt i P x :=
      perm (fun u => P (put x i u))
    have := g.bin (put x i a)
    have := g.bin (put x i b)
    have := g.bin (put x i c)
    have := g.marks i x
    omega
  have dom (w : Cut) (fit : ∀ x, allAt i (M i) x ≤ P (put x i w)) (x) :
      slice (allAt i (M i)) i w x ≤ slice P i w x := by
    unfold slice; split
    · rename_i eq
      have := fit x
      rw [←eq,put_back] at this
      exact this
    omega
  apply Nat.le_trans (twin M i perm)
  exact Nat.add_le_add (keep g h i b (dom b (fun x => (pair x).1)) sb)
    (keep g h i c (dom c (fun x => (pair x).2)) sc)

end Ternary.Active.Refine.Foot.Extra
