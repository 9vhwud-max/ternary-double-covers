import Ternary.PineCross

/-! Pool the transverse charges before majorizing a single box. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

def owed (L : List (Box d)) (c : Window d) (_ : Box d) :=
  if (units L c).length = 2 then wide L c * count L c else 0

def paid (L : List (Box d)) (c : Window d) (b : Box d) :=
  if (units L c).length = 2 then wide L c else count L c * (pairs b - count L c)

theorem sumI_end (f : Fin d → Nat) (b : Nat) :
    sumI (fun i => f i*b) = sumI f*b := by
  simpa only [Nat.mul_comm b] using sumI_mul b f

private theorem owe_sum (L : List (Box d)) (c : Window d) :
    sumI (fun i => sumI (fun j => left L i j c)) = total (units L c) (owed L c) := by
  unfold owed
  by_cases hn : (units L c).length = 2
  · simp only [left,debit,hn,ite_true,total_const,sumI_mul,sumI_end,count,wide]
    grind
  simp only [left,debit,hn,ite_false,total_const,Nat.mul_zero,Nat.zero_mul,sumI_zero]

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

private theorem paid_sum (L : List (Box d)) (c : Window d) :
    sumI (fun i => sumI (fun j => right L i j c)) = total (units L c) (paid L c) := by
  unfold paid
  by_cases hn : (units L c).length = 2
  · simp only [right,debit,credit,hn,ite_true,Nat.mul_zero,Nat.zero_add,sumI_mul,
      sumI_delta,Nat.mul_one,total_const,wide]
    grind
  simp only [right,debit,credit,hn,ite_false,Nat.zero_mul,Nat.add_zero,sumI_mul,
    sumI_end,gaps,total_scale,count]

theorem pool (P Q : Nat) (h : Double L) :
    census P Q (fun c => total (units L c) (owed L c)) ≤
      census P Q (fun c => total (units L c) (paid L c)) := by
  have he := sumI_mono (fun i => sumI_mono (fun j => cross P Q h i j))
  simp only [← census_sumI,owe_sum,paid_sum] at he
  exact he

end Ternary.Chart.Pine
