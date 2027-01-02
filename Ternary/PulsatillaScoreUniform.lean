import Ternary.PulsatillaScoreGlobal

/-! A dimension-only simplification. -/
namespace Ternary.PulsatillaScore
open Cycle Lift
set_option maxHeartbeats 24200000
set_option maxRecDepth 24206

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
theorem uniform (h : Double L) (e : Colors d) :
    4*2^d≤(d+4)*reservoir L e := by
  have f := PulsatillaScore.global h e
  have q : (d+2)*(d+6)≤(d+4)*(d+4) := by grind
  have w := Nat.le_trans f (Nat.mul_le_mul_right (reservoir L e) q)
  rw [Nat.mul_assoc (d+4),Nat.mul_comm (d+4)] at w
  exact Nat.le_of_mul_le_mul_right w (by omega)

end Ternary.PulsatillaScore
