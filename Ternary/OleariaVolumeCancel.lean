import Ternary.OleariaSumArea

/-! Turn the upper moment estimate into a lower bound with a reserve. -/
namespace Ternary.OleariaVolume
open Cycle Lift
set_option maxHeartbeats 21630000
set_option maxRecDepth 21636

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail NerineTwo NerineWide NerineExact NerineSignal
open OleariaShare OleariaLocal OleariaFace OleariaTrigger
variable {U V : List (Box d)}
open OleariaScope
open OleariaSource
open OleariaClasses
open OleariaTrace
open OleariaCut
open OleariaSum
theorem cancel {q t x z : Nat} (v : 0<t)
    (e : q+t*x=2*(t*t)) (a : (k+1)*q+(k+2)*(t*z)≤(k+2)*(t*t)) :
    k*t+(k+2)*z≤(k+1)*x := by
  have w := congrArg (fun n => (k+1)*n) e
  change (k+1)*(q+t*x)=(k+1)*(2*(t*t)) at w
  rw [Nat.mul_add,Nat.mul_left_comm (k+1) 2] at w
  apply Nat.le_of_mul_le_mul_left _ v
  rw [Nat.mul_add,Nat.mul_left_comm t k,Nat.mul_left_comm t (k+2),
    Nat.mul_left_comm t (k+1)]
  rw [Nat.succ_mul (k+1) (t*t)] at a
  rw [Nat.succ_mul k (t*t)] at a w
  omega

end Ternary.OleariaVolume
