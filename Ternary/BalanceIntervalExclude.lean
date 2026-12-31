import Ternary.BalanceIntervalPrice

/-! The blockUp price contradiction. -/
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
theorem slot3 : Cap fees 5 3 (1,1,0) true := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot4 : Cap fees 5 3 (2,2,1) true := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot5 : Cap fees 5 3 (2,2,2) true := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem impossible {T : Nat} {F : Data} (z : 0<T)
    (p : Test block (blockSigns true) F T) : False := by
  apply refute z p fees 5 (pack 3 3 3 3 3 3)
  · apply BalanceBoth.lookup
    · exact slot0
    · exact slot1
    · exact slot2
    · exact slot3
    · exact slot4
    · exact slot5
  decide

end Ternary.BalanceInterval
