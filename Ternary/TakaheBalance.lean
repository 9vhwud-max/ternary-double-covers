import Ternary.TakaheCollision

/-! A stronger lower-rank price after removing the collision. -/
namespace Ternary.Takahe
open Lower Chart
set_option maxHeartbeats 2540000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem overhead (h : Mixed A U) (z : Base A U) : 28 ≤ 3*C A 3+6*C U 2 := by
  have w : sumI (fun _ : Fin 4 => 7*1) ≤ sumI (fun i => D A 3 i+3*D U 2 i) := by
    apply sumI_mono
    intro i
    have := (payment h z i).1
    have e : ¬(D A 3 i=6 ∧ D U 2 i=0) := fun a => exclude h i ⟨z,a⟩
    omega
  simp only [sumI_add,sumI_mul,degree_sum,Myrtle.sumOne] at w
  omega

theorem balance (h : Mixed A U) (z : Base A U) :
    18 ≤ 2*C A 3+3*C U 2 := by
  have a := overhead h z
  have r := Brambling.third_price h
  have v := mass4 h
  unfold Base at z
  by_cases w : C U 2≤1
  · omega
  · by_cases t : C U 2=2 <;> omega

end Ternary.Takahe
