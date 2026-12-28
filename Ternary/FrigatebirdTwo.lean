import Ternary.FrigatebirdRefine

/-! A tight two-square direction forces a mask square through each axis. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem two_axis (h : Mixed A U) (p : Root A U)
    (c : C A 2=2) (t : C A 3=4) (v : C U 1=4)
    {i : Fin 4} (l : D U 1 i=1)
    (e : dues A U+2*light A U i=51) : 1≤D U 2 i := by
  by_cases y : D U 2 i=0
  · have d : D A 2 i=2 ∧ D A 3 i=3 := by
      have := degree_le A 2 i
      have := degree_le A 3 i
      have := Takahe.square_direction h p.1 p.2.1 i
      unfold dues light at e
      omega
    obtain ⟨r,j⟩ := zero_letter h p c i
    have b := tight_points h p l e
    have k : C (restrictList U i r) 1≤1 := by
      have z := (counts p i).2.2.2
      simp only [sum3] at z
      have := (b 0).2.1
      have := (b 1).2.1
      have := (b 2).2.1
      have u : r=0 ∨ r=1 ∨ r=2 := by exact (show ∀ r : Fin 3, r=0 ∨ r=1 ∨ r=2 by decide) r
      rcases u with rfl|rfl|rfl <;> omega
    have := (b r).2.2 k j
    have a := refined A i r 2
    simp only [Nat.reduceAdd] at a
    omega
  · omega

theorem two (h : Mixed A U) (p : Root A U)
    (c : C A 2=2) (t : C A 3=4) (v : C U 1=4) (w : C U 2=1) : False := by
  have l (i) : D U 1 i=1 := by
    apply constant_at (f:=D U 1)
    · intro j
      have := degree_le A 2 j
      have := square_or_line h p j
      omega
    · rw [degree_sum]; omega
  have d : dues A U=25 := by unfold dues; omega
  have m (i) : light A U i=13 := by
    apply constant_at (f:=light A U)
    · intro j
      have := (local_price h p (Nat.le_of_eq (l j))).1
      omega
    · rw [light_sum]; omega
  have z : sumI (fun _ : Fin 4 => 1)≤sumI (D U 2) := by
    apply sumI_mono
    intro j
    apply two_axis h p c t v (l j)
    rw [m,d]
  rw [Myrtle.sumOne,degree_sum] at z
  omega

end Ternary.Frigatebird
