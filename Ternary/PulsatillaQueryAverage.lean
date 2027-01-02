import Ternary.PulsatillaQueryWeight

/-! The full query demand at any nonnegative offset. -/
namespace Ternary.PulsatillaQuery
open Cycle Lift
set_option maxHeartbeats 24040000
set_option maxRecDepth 24046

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
theorem average (d t : Nat) :
    2*area (weight t (d:=d))=2^d*(2*t+d) := by
  induction d generalizing t with
  | zero => simp [area,weight]
  | succ d ih =>
    rw [area,Nat.mul_add]
    simp only [weight_grow,Bool.false_eq_true,↓reduceIte,ih,Nat.pow_succ]
    grind

end Ternary.PulsatillaQuery
