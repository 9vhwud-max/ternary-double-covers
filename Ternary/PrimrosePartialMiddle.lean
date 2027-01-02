import Ternary.PrimroseCancelQuiet

/-! Exponential deficit bound for a central section. -/
namespace Ternary.PrimrosePartial
open Cycle Lift
set_option maxHeartbeats 23390000
set_option maxRecDepth 23396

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
theorem middle (h : Block 2 C X Y) (e : Y.length=2^C.length)
    (l : Delayed (2^C.length) 1 k Y (special C)) :
    2^k*2^C.length ≤ 2^k*X.length+2^C.length :=
  tax (Nat.pow_pos (by decide)) (OleariaSum.area h) (transfer h.1 e l)

end Ternary.PrimrosePartial
