import Ternary.FantailHub

/-! Column counting forces eleven incidences when both stars occur. -/
namespace Ternary.Fantail
open Lower Chart
set_option maxHeartbeats 2770000
set_option maxRecDepth 4096

open Greylag Rosella Rufous
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
theorem columns (B : Pool I) (i j : I) (u : Cut) :
    Greylag.four (common_row B i j u) =
      Greylag.four (fun w => cell B i j u w * row B j i w) := by
  have r (w : Cut) : Greylag.four (fun v => cell B i j v w) = row B j i w := by
    simp only [reflect B i j];rfl
  unfold common_row
  rw [exchange (fun v w => cell B i j u w * cell B i j v w)]
  apply congrArg Greylag.four
  funext w
  rw [four_mul,r]

theorem col_step (h : Three B j) (g : Pin B j) (i : I) (u w : Cut) :
    cell B i j u w * row B j i w + 2 ≤ row B j i w + 2*cell B i j u w := by
  have r := row_cost h g i w
  have a : cell B i j u w≤1 := le_one _
  rcases (show cell B i j u w=0 ∨ cell B i j u w=1 by omega) with e|e <;>
    rw [e] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem intersection (h : Three B j) (g : Pin B j) (i : I) (u : Cut) :
    Greylag.four (common_row B i j u)+8 ≤ area B i j + 2*row B i j u := by
  have t := four_mono (col_step h g i u)
  rw [four_add,four_add,four_mul] at t
  rw [columns,transpose]
  exact t

theorem eleven (h : Three B i) (g : Pin B i) (s : Three B j) (r : Pin B j) :
    11≤area B i j := by
  by_cases d : area B i j≤10
  · obtain ⟨a,ha⟩ := hub_exists h g
    have := at_most_three h g s d (some a)
    have := anchor ha j
    have := intersection s r i (some a)
    omega
  omega

end Ternary.Fantail
