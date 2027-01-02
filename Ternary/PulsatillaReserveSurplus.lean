import Ternary.PulsatillaReserveObstruction

/-! Exponential excess from bounded-width safe rows. -/
namespace Ternary.PulsatillaReserve
open Cycle Lift
set_option maxHeartbeats 24230000
set_option maxRecDepth 24236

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
open PulsatillaCredit
open PulsatillaScore
open PulsatillaLifted
open PulsatillaPrice
theorem surplus (h : Double L) (z : Capped L e k) (v : MaskList.Safe L e) :
    cap d*2^k*2^d+2*2^d*(d+4)≤cap d*2^k*L.length := by
  have r := raw h z
  have a := Nat.mul_le_mul_left (cap d*2^k) (MaskList.reserve_bound h v)
  rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 2] at a
  grind

end Ternary.PulsatillaReserve
