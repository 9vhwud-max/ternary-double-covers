import Ternary.BalanceIntervalExclude

/-! Three caps for the blockDown three-axis orientation. -/
namespace Ternary.BalancePacking
open Cycle Lift
set_option maxHeartbeats 8480000
set_option maxRecDepth 8486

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
  [(4,0,1,2),
   (10,0,2,0),
   (4,0,2,2),
   (4,1,1,1),
   (10,1,2,0),
   (4,1,2,1),
   (10,2,0,0),
   (2,2,0,1),
   (4,2,0,2),
   (10,2,1,0),
   (2,2,1,1)]

theorem slot0 : Cap fees 15 5 (0,0,0) false := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot1 : Cap fees 15 5 (0,1,0) false := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot2 : Cap fees 15 5 (1,0,0) false := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

end Ternary.BalancePacking
