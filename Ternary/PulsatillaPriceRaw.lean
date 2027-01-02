import Ternary.PulsatillaLiftedCompare

/-! The ordinary reserve at a capped reference. -/
namespace Ternary.PulsatillaPrice
open Cycle Lift
set_option maxHeartbeats 24220000
set_option maxRecDepth 24226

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
theorem raw (h : Double L) (z : Capped L e k) :
    4*2^d*(d+4)≤cap d*2^k*MaskCorner.reserve L e := by
  rw [Nat.mul_assoc (cap d)]
  exact Nat.le_trans (PulsatillaScore.global h e) (Nat.mul_le_mul_left _ (PulsatillaLifted.compare z))

end Ternary.PulsatillaPrice
