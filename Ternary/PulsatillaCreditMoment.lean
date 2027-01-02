import Ternary.PulsatillaCreditAdd

/-! The total charge includes a width and distance penalty. -/
namespace Ternary.PulsatillaCredit
open Cycle Lift
set_option maxHeartbeats 24190000
set_option maxRecDepth 24196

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
open PulsatillaTally
open PulsatillaUpper
open PulsatillaOffset
open PulsatillaGap
theorem moment (h : Double L) (e : Colors d) :
    4*2^d*(d+4)+loss L e≤cap d*reservoir L e := by
  rw [←PulsatillaCredit.add]
  have k := weighted h e
  grind

end Ternary.PulsatillaCredit
