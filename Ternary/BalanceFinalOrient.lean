import Ternary.BalanceCommonTransport

/-! Both signs of both layouts exceed the nine-unit ceiling. -/
namespace Ternary.BalanceFinal
open Cycle Lift
set_option maxHeartbeats 8500000
set_option maxRecDepth 8506

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
open BalanceSpread (Cell Profile Data Fees applyAt charge scale Test Cap refute)
open BalanceBoth (pack link block linkSigns blockSigns)
open BalanceCommon (Layout palette colors)
theorem link_impossible {T : Nat} (x : Bool) (z : 0<T) {F : Data} :
    ¬Test link (linkSigns x) F T := by
  intro b
  cases x
  · exact BalanceTrace.impossible z b
  exact BalanceTilt.impossible z b

theorem block_impossible {T : Nat} (x : Bool) (z : 0<T) {F : Data} :
    ¬Test block (blockSigns x) F T := by
  intro b
  cases x
  · exact BalancePacking.impossible z b
  exact BalanceInterval.impossible z b

end Ternary.BalanceFinal
