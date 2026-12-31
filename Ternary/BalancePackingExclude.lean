import Ternary.BalancePackingPrice

/-! The blockDown price contradiction. -/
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
theorem slot3 : Cap fees 15 5 (1,1,0) false := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot4 : Cap fees 15 11 (2,2,1) false := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem slot5 : Cap fees 15 11 (2,2,2) false := by
  intro T f h
  simp (config := { decide := true }) [fees,charge,applyAt,at3,mass,Signed,good,bad] at h ⊢
  omega

theorem impossible {T : Nat} {F : Data} (z : 0<T)
    (p : Test block (blockSigns false) F T) : False := by
  apply refute z p fees 15 (pack 5 5 5 5 11 11)
  · apply BalanceBoth.lookup
    · exact slot0
    · exact slot1
    · exact slot2
    · exact slot3
    · exact slot4
    · exact slot5
  decide

end Ternary.BalancePacking
