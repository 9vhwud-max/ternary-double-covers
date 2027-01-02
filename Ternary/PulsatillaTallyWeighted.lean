import Ternary.PulsatillaTallyTable

/-! A reference-by-reference directed inequality. -/
namespace Ternary.PulsatillaTally
open Cycle Lift
set_option maxHeartbeats 24150000
set_option maxRecDepth 24156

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
open PulsatillaBase
open PulsatillaStrict
open PulsatillaBalance
open PulsatillaSeat
open PulsatillaHits
open PulsatillaRisk
open PulsatillaTilt
open PulsatillaArea
theorem weighted (h : Double L) (e : Colors d) :
    2*2^d*(d+4)≤total L (price e) := by
  rw [←table,Nat.mul_assoc,Nat.add_comm d 4]
  exact Nat.mul_le_mul_left 2 (PulsatillaArea.floor h 2 e)

end Ternary.PulsatillaTally
