import Ternary.PulsatillaAreaFloor

/-! Removing a common factor of two. -/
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
theorem table (e : Colors d) (L : List (Box d)) :
    2*total L (outer 2 e)=total L (price e) := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [total_cons,total_cons,Nat.mul_add,exact_price,ih]

end Ternary.PulsatillaTally
