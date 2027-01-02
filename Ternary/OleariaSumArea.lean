import Ternary.OleariaSumUnit

/-! Express the weighted volume using the square of the binary size. -/
namespace Ternary.OleariaSum
open Cycle Lift
set_option maxHeartbeats 21620000
set_option maxRecDepth 21626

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
theorem area (h : Block 2 C X Y) :
    total Y (special C)+2^C.length*X.length=2*(2^C.length*2^C.length) := by
  rw [unit h, Nat.mul_comm _ 2,Nat.mul_left_comm]

end Ternary.OleariaSum
