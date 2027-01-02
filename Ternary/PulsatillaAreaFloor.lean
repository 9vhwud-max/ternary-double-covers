import Ternary.PulsatillaAreaSwap

/-! The aggregate toll has a universal lower bound. -/
namespace Ternary.PulsatillaArea
open Cycle Lift
set_option maxHeartbeats 24140000
set_option maxRecDepth 24146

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
theorem floor (h : Double L) (t : Nat) (e : Colors d) :
    2^d*(2*t+d)≤total L (outer t e) := by
  rw [←swap,←average,←Marshjay.mul]
  exact Marshjay.mono _ _ fun u => by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (two h e u)

end Ternary.PulsatillaArea
