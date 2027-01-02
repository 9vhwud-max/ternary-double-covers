import Ternary.PulsatillaQueryAverage

/-! A weighted total on the query cube. -/
namespace Ternary.PulsatillaCut
open Cycle Lift
set_option maxHeartbeats 24050000
set_option maxRecDepth 24056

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
def toll (t : Nat) (f : Bits d → Nat) := area (fun u => weight t u*f u)

theorem join (t : Nat) (f g : Bits d → Nat) :
    toll t (fun u => f u+g u)=toll t f+toll t g := by
  unfold toll
  simp only [Nat.mul_add,Marshjay.add]

end Ternary.PulsatillaCut
