import Ternary.PrimroseTotalOutside

/-! Combine central and noncentral sections without a count assumption. -/
namespace Ternary.PrimroseTotal
open Cycle Lift
set_option maxHeartbeats 23400000
set_option maxRecDepth 23406

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
open PrimroseCancel
open PrimrosePartial
theorem full (h : Block 2 C X Y)
    (l : Y.length=2^C.length → Delayed (2^C.length) 1 k Y (special C)) :
    2^k*(2*2^C.length) ≤ 2^k*(X.length+Y.length)+2^C.length := by
  by_cases e : Y.length=2^C.length
  · have v := middle h e (l e)
    rw [e,Nat.mul_add,Nat.mul_left_comm _ 2]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ (outside h e)) (Nat.le_add_right _ _)

end Ternary.PrimroseTotal
