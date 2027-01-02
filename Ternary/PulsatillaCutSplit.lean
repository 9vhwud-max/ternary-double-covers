import Ternary.PulsatillaCutSum

/-! Splitting the charge at the first axis. -/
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
theorem split (t : Nat) (f : Bits (d+1) → Nat) :
    toll t f=toll t (fun u => f (grow false u))+toll (t+1) (fun u => f (grow true u)) := by
  unfold toll
  rw [area]
  simp only [weight_grow,Bool.false_eq_true,↓reduceIte]

end Ternary.PulsatillaCut
