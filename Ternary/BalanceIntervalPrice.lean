import Ternary.BalanceTraceExclude

/-! Three caps for the blockUp three-axis orientation. -/
namespace Ternary.BalanceInterval
open Cycle Lift
set_option maxHeartbeats 8470000
set_option maxRecDepth 8476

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
def fees : Fees :=
  [(2,0,0,0),
   (2,0,1,0),
   (2,0,2,2),
   (2,1,0,0),
   (2,1,1,0),
   (2,1,2,1),
   (2,2,0,2),
   (2,2,1,1),
   (2,2,2,1),
   (2,2,2,2)]

theorem slot0 : Cap fees 5 3 (0,0,0) true := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot1 : Cap fees 5 3 (0,1,0) true := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot2 : Cap fees 5 3 (1,0,0) true := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

end Ternary.BalanceInterval
