import Ternary.PrimroseCancelTax

/-! Eliminate the area factor when there is no excess. -/
namespace Ternary.PrimroseCancel
open Cycle Lift
set_option maxHeartbeats 23380000
set_option maxRecDepth 23386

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
theorem base {t x y : Nat} (w : 0<t) (e : y+t*x=2*(t*t))
    (f : y≤t*t) : t≤x := by
  apply Nat.le_of_mul_le_mul_left _ w
  omega

end Ternary.PrimroseCancel
