import Ternary.PulsatillaPriceCount

/-! A quantitative charge for any reference at a deficit. -/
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
theorem obstruction (h : Double L) (z : Capped L e k) (v : L.length≤2^d) :
    4*2^d*(d+4)+cap d*2^k*(2*(2^d-L.length))≤cap d*2^k*MaskWord.expense L e := by
  have r := raw h z
  have a := (MaskWord.debt h e v).1
  have b := Nat.mul_le_mul_left (cap d*2^k) a
  rw [Nat.mul_add] at b
  exact Nat.le_trans (Nat.add_le_add_right r _) b

end Ternary.PulsatillaReserve
