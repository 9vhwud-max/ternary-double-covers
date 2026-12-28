import Ternary.FrigatebirdBills

/-! Four squares leave too few lines for the tight direction. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem thin_lines (h : Mixed A U) (p : Root A U)
    (c : C A 2=4) (v : C U 1=2) (i : Fin 4) : D U 1 i≤1 := by
  let f := fun j => D A 2 j+3*D U 1 j
  have q : sumI f=14 := by
    unfold f
    rw [sumI_add,sumI_mul,degree_sum,degree_sum]
    omega
  have g (j) : 3≤f j := by
    have := square_or_line h p j
    unfold f
    omega
  have b : sumI f=sumI (fun j => f j-3) + sumI (fun _ : Fin 4 => 3*1) := by
    rw [←sumI_add]
    congr 1
    funext j
    have := g j
    omega
  rw [sumI_mul,Myrtle.sumOne] at b
  have z := sumI_ge (fun j => f j-3) i
  have : f i≤5 := by omega
  unfold f at this
  omega

theorem four (h : Mixed A U) (p : Root A U)
    (c : C A 2=4) (t : C A 3=7) (v : C U 1=2) (w : C U 2=0) : False := by
  have z : sumI (fun i => 16*1 + D U 1 i) ≤ sumI (light A U) := by
    apply sumI_mono
    intro i
    have k := thin_lines h p c v i
    have g := (local_price h p k).1
    have d : dues A U=21 := by unfold dues; omega
    by_cases l : D U 1 i=1
    · have q : light A U i≠15 := by
        intro e
        have b := tight_points h p l (by omega)
        have y := (counts p i).2.2.2
        simp only [sum3] at y
        have := degree_le U 2 i
        have := (b 0).2.1
        have := (b 1).2.1
        have := (b 2).2.1
        omega
      unfold light at *
      omega
    · unfold light at *
      omega
  rw [sumI_add,sumI_mul,Myrtle.sumOne,degree_sum,light_sum] at z
  omega

end Ternary.Frigatebird
