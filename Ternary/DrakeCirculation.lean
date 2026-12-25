import Ternary.DrakeShift

/-! Sum both sides of the transfer over all directions and marked boxes. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
def spend (L : List (Box d)) (c : Window d) (_ : Box d) :=
  factor (units L c).length * (wide L c * count L c)
def collect (L : List (Box d)) (c : Window d) (b : Box d) :=
  4*(wide L c*(pairs b-count L c)) + factor (units L c).length * wide L c

private theorem spend_sum (L : List (Box d)) (c : Window d) :
    sumI (fun i => sumI (fun j => sent L i j c)) = total (units L c) (spend L c) := by
  unfold spend
  simp only [sent,unpaid,total_const,sumI_mul,sumI_end,count,wide]
  unfold debt
  grind

private theorem gaps (L : List (Box d)) (c : Window d) :
    sumI (fun j => if live L c j = 1 then 0 else slots L c j) =
      total (units L c) (fun b => pairs b - count L c) := by
  have he (j : Fin d) :
      (if live L c j = 1 then 0 else slots L c j) + live L c j*(units L c).length = slots L c j := by
    have ht := live_bit L c j
    by_cases hj : live L c j = 1
    · simp [hj,slot_all L c j hj]
    simp [show live L c j = 0 by omega]
  have hu := congrArg sumI (funext he)
  rw [sumI_add, sumI_end] at hu
  have eq : sumI (slots L c) = total (units L c) pairs := by
    unfold slots
    rw [sumI_swap]
    simp only [sumI_pairs]
  rw [eq, ←count] at hu
  have hb : total (units L c) (fun b => pairs b - count L c) + count L c * (units L c).length =
      total (units L c) pairs := by
    rw [← total_const, ← total_plus]
    apply Nat.le_antisymm <;> apply total_le <;> intro b h <;>
      have hx := pair_allowance L c b h <;> omega
  omega

private theorem refund_sum (L : List (Box d)) (c : Window d) :
    sumI (fun j => refund (live L c j) (slots L c j)) =
      4*total (units L c) (fun b => pairs b-count L c) := by
  rw [← gaps L c, ← sumI_mul]
  apply congrArg sumI
  funext i
  unfold refund; split <;> omega

private theorem collect_sum (L : List (Box d)) (c : Window d) :
    sumI (fun i => sumI (fun j => received L i j c)) = total (units L c) (collect L c) := by
  unfold collect
  simp only [received,unpaid,sumI_add,sumI_mul,sumI_delta,Nat.mul_one,sumI_end,refund_sum,
    total_plus,total_const,total_scale,wide]
  unfold debt
  grind

theorem circulation (P Q : Nat) (h : Double L) :
    census P Q (fun c => total (units L c) (spend L c)) ≤
      census P Q (fun c => total (units L c) (collect L c)) := by
  have he := sumI_mono (fun i => sumI_mono (fun j => shifted P Q h i j))
  simp only [← census_sumI,spend_sum,collect_sum] at he
  exact he

end Ternary.Drake
