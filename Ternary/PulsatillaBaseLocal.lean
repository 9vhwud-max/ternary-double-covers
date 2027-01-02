import Ternary.PulsatillaMatchRoom

/-! Which sides obstruct the high condition. -/
namespace Ternary.PulsatillaBase
open Cycle Lift
set_option maxHeartbeats 24070000
set_option maxRecDepth 24076

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
open PulsatillaFold
open PulsatillaScalar
open PulsatillaProduct
open PulsatillaExact
open PulsatillaOdd
open PulsatillaGauge
open PulsatillaSmall
open PulsatillaTwin
open PulsatillaIntro
open PulsatillaMap
open PulsatillaMark
open PulsatillaLift
open PulsatillaFuse
open PulsatillaToken
open PulsatillaChoose
open PulsatillaDirection
open PulsatillaQuery
open PulsatillaCut
open PulsatillaMatch
def Upper (e : Colors d) (b : Box d) :=
  MaskGate.Sub (MaskSource.mask e b) (Snowjay.form b)

theorem local_test (v : Fin 3) (s : Side) :
    (Amberwing.tag s=v → Snowjay.bit s=true) ↔ s≠.omitOne v := by
  cases s with
  | one a | omitOne a => revert v a; decide

end Ternary.PulsatillaBase
