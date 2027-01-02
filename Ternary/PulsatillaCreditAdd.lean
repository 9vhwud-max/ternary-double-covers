import Ternary.PulsatillaGapWidth

/-! Accounting for every copy in the list. -/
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
def reservoir (L : List (Box d)) (e : Colors d) := total L (fuel e)
def loss (L : List (Box d)) (e : Colors d) :=
  total L (fun b => fuel e b*PulsatillaOffset.error e b)

theorem add (L : List (Box d)) (e : Colors d) :
    2*total L (price e)+loss L e=cap d*reservoir L e := by
  unfold loss reservoir
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [total_cons,Nat.mul_add]
    have f := offset e b
    omega

end Ternary.PulsatillaCredit
