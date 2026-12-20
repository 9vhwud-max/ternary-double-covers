import Ternary.FootSize

/-! Project the marked lines in a light direction to a transversal.
Remaining marked lines off a distinguished slice either consume a point
not on these lines, or project to *distinct* three-point lines there. -/
namespace Ternary.Active.Refine.Foot.Extra
open Lower hiding slice
open SmallGrid Chart
variable {d : Nat} {L : List (Box d)} {P : Window d → Nat}
    {M : Fin d → Window d → Nat} {i j : Fin d}

theorem single (f : Window d → Nat) (i : Fin d) (a : Cut) (x : Window d) :
    allAt i (slice f i a) x = f (put x i a) := by
  cases a with
  | none => simp [allAt,sum4,sum3,slice,axis_put_self]
  | some t =>
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with e|e|e <;> subst t <;>
      simp [allAt,sum4,sum3,slice,axis_put_self]

private theorem push (f : Window d → Nat) (i : Fin d) (a : Cut) :
    census 1 1 (slice (allAt i f) i a) = census 1 1 f := by
  have eq : allAt i (slice (allAt i f) i a) = allAt i f := by
    funext x
    rw [single]; simp only [allAt,sum4,sum3,put_twice]
  have e := congrArg (census 1 1) eq
  rw [average,average] at e
  omega

private def rest (P : Window d → Nat) (M : Fin d → Window d → Nat)
    (i : Fin d) (a : Cut) (x : Window d) :=
  if axis x i = a then 0 else P x - allAt i (M i) x

private theorem rest_cost (g : Grid L P M) (i : Fin d) (a : Cut) :
    census 1 1 (rest P M i a) + census 1 1 (slice P i a) +
      2*census 1 1 (M i) ≤ census 1 1 P := by
  have row (x) : allAt i (rest P M i a) x + allAt i (slice P i a) x +
      2*allAt i (M i) x ≤ allAt i P x := by
    rcases g.marks i x with z|⟨one,three⟩
    · have e (u : Cut) :
          rest P M i a (put x i u) + slice P i a (put x i u) = P (put x i u) := by
        have h : allAt i (M i) (put x i u) = 0 := by
          simpa only [allAt,sum4,sum3,put_twice] using z
        unfold rest slice; rw [h]; split <;> omega
      rw [z]
      have := e none
      have := e (some 0)
      have := e (some 1)
      have := e (some 2)
      simp only [allAt,sum4,sum3]; omega
    have e (u : Cut) : rest P M i a (put x i u) = 0 := by
      have h : allAt i (M i) (put x i u) = 1 := by
        simpa only [allAt,sum4,sum3,put_twice] using one
      have := g.bin (put x i u)
      unfold rest; rw [h]; split <;> omega
    have z : allAt i (rest P M i a) x=0 := by simp [allAt,sum4,sum3,e]
    rw [z,single]
    have := g.bin (put x i a)
    omega
  have all := census_mono 1 1 row
  simp only [census_add,census_mul,average] at all
  omega

def inside (M : Fin d → Window d → Nat) (i j : Fin d) (x : Window d) :=
  if 3 ≤ allAt j (allAt i (M i)) x then M j x else 0

def traceM (M : Fin d → Window d → Nat) (i : Fin d) (a : Cut)
    (j : Fin d) : Window d → Nat :=
  if j=i then fun _ => 0 else slice (allAt i (inside M i j)) i a

private theorem inside_row (M : Fin d → Window d → Nat) (i j : Fin d) (x : Window d) (e : i≠j) :
    allAt j (allAt i (inside M i j)) x =
      if 3 ≤ allAt j (allAt i (M i)) x then allAt i (allAt j (M j)) x else 0 := by
  have row (v u : Cut) : allAt j (allAt i (M i)) (put (put x j v) i u) =
      allAt j (allAt i (M i)) x := by
    simp only [allAt,sum4,sum3,put_comm _ _ _ _ _ e,put_twice]
  by_cases test : 3 ≤ allAt j (allAt i (M i)) x
  · have eq (v u : Cut) : inside M i j (put (put x j v) i u) = M j (put (put x j v) i u) := by
      rw [inside,row,ite_eq_left test]
    rw [ite_eq_left test]
    simp only [allAt,sum4,sum3,eq]
    simp only [put_comm _ _ _ _ _ (Ne.symm e)]
    omega
  have eq (v u : Cut) : inside M i j (put (put x j v) i u) = 0 := by
    rw [inside,row,ite_eq_right test]
  rw [ite_eq_right test]
  simp only [allAt,sum4,sum3,eq,Nat.add_zero]

theorem supported (g : Grid L P M) (h : Double L) (i : Fin d) (a : Cut) :
    Marks (slice (allAt i (M i)) i a) (traceM M i a) := by
  intro j x
  by_cases e : j=i
  · left; simp [traceM,e,allAt,sum4,sum3]
  rw [traceM,ite_eq_right e]
  by_cases ax : axis x i=a
  · have eq (f : Window d → Nat) : allAt j (slice f i a) x = allAt j f x := by
      simp only [allAt,sum4,sum3,slice,axis_put_other _ _ _ _ e,ite_eq_left ax]
    rw [eq,eq,inside_row _ _ _ _ (Ne.symm e)]
    split
    · rename_i many
      have cap := perp g h (Ne.symm e) x many
      omega
    exact .inl rfl
  left
  simp [allAt,sum4,sum3,slice,axis_put_other _ _ _ _ e,ax]

private theorem bill (g : Grid L P M) (ne : j≠i) (a : Cut) :
    census 1 1 (M j) ≤ census 1 1 (sectionM M i a j) +
      census 1 1 (traceM M i a j) + census 1 1 (rest P M i a) := by
  have row (x) : allAt j (M j) x ≤ allAt j (slice (M j) i a) x +
      allAt j (inside M i j) x + allAt j (rest P M i a) x := by
    by_cases ax : axis x i=a
    · have e : allAt j (slice (M j) i a) x = allAt j (M j) x := by
        simp only [allAt,sum4,sum3,slice,axis_put_other _ _ _ _ ne,ite_eq_left ax]
      omega
    by_cases high : 3 ≤ allAt j (allAt i (M i)) x
    · have e (v) : inside M i j (put x j v) = M j (put x j v) := by
        apply ite_eq_left
        simpa only [allAt,sum4,sum3,put_twice] using high
      simp only [allAt,sum4,sum3,e]; omega
    have restL (v) : P (put x j v) ≤
        rest P M i a (put x j v) + allAt i (M i) (put x j v) := by
      rw [rest,axis_put_other _ _ _ _ ne,ite_eq_right ax]; omega
    have r : allAt j P x ≤ allAt j (rest P M i a) x + allAt j (allAt i (M i)) x := by
      have := restL none
      have := restL (some 0)
      have := restL (some 1)
      have := restL (some 2)
      simp only [allAt,sum4,sum3] at *; omega
    have := g.marks j x
    omega
  have y := census_mono 1 1 row
  simp only [census_add,average] at y
  rw [traceM,sectionM,ite_eq_right ne,ite_eq_right ne,push]
  omega

theorem project_raw (g : Grid L P M) (i : Fin d) (a : Cut)
    (pos : 0 < census 1 1 (M i)) :
    amount M ≤ amount (sectionM M i a) + census 1 1 (M i) +
      amount (traceM M i a) +
      (census 1 1 P - census 1 1 (slice P i a) - 2*census 1 1 (M i)) *
      (sumI (live M)-1) := by
  let z := census 1 1 (rest P M i a)
  let t := census 1 1 (M i)
  have each (j) : census 1 1 (M j) + z*(if j=i then 1 else 0) ≤
      census 1 1 (sectionM M i a j) + census 1 1 (traceM M i a j) +
      t*(if j=i then 1 else 0) + z*live M j := by
    by_cases ne : j=i
    · subst j
      simp only [ite_true,Nat.mul_one,live,ite_eq_right (Nat.ne_of_gt pos),t]
      omega
    rw [ite_eq_right ne,Nat.mul_zero,Nat.mul_zero]
    by_cases nz : census 1 1 (M j)=0
    · omega
    rw [live,ite_eq_right nz,Nat.mul_one]
    have := bill g ne a
    unfold z; omega
  have s := sumI_mono each
  simp only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,←amount_sum] at s
  have k : 1 ≤ sumI (live M) := by
    have h := sumI_ge (live M) i
    rw [live,ite_eq_right (Nat.ne_of_gt pos)] at h
    exact h
  have zcap : z ≤ census 1 1 P - census 1 1 (slice P i a) - 2*t := by
    have := rest_cost g i a
    unfold z t; omega
  have prod := Nat.mul_le_mul_right (sumI (live M)-1) zcap
  rw [Nat.mul_sub,Nat.mul_one] at prod
  change amount M ≤ _ + t + amount (traceM M i a) + (_ - _ - 2*t) * _
  omega

theorem project (g : Grid L P M) (h : Double L) (i : Fin d) (a : Cut)
    (pos : 0 < census 1 1 (M i)) (small : census 1 1 (M i) ≤ 43) :
    amount M ≤ amount (sectionM M i a) + census 1 1 (M i) +
      capacity (census 1 1 (M i)) +
      (census 1 1 P - census 1 1 (slice P i a) - 2*census 1 1 (M i)) *
      (sumI (live M)-1) := by
  have bound (x) : slice (allAt i (M i)) i a x ≤ 1 := by
    have := g.marks i x
    unfold slice; split <;> omega
  have charge : amount (traceM M i a) ≤ capacity (census 1 1 (M i)) := by
    have k := local_capacity _ _ bound (supported g h i a) (by rw [push]; exact small)
    rw [push] at k
    exact k
  have := project_raw g i a pos
  omega

end Ternary.Active.Refine.Foot.Extra
