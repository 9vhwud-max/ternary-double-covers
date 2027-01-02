import Ternary.PulsatillaOffsetCoefficient

/-! An exact pointwise remainder for all pair counts. -/
namespace Ternary.PulsatillaOffset
open Cycle Lift
set_option maxHeartbeats 24170000
set_option maxRecDepth 24176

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
def error (e : Colors d) (b : Box d) :=
  dist (d+2) (2*pairs b)^2+2*width e b*(pairs b+1)

theorem offset (e : Colors d) (b : Box d) :
    2*price e b+fuel e b*error e b=cap d*fuel e b := by
  unfold price error
  rw [Nat.mul_left_comm 2,←Nat.mul_add,←Nat.add_assoc,
    coefficient (dimension e b),Nat.mul_comm]

end Ternary.PulsatillaOffset
