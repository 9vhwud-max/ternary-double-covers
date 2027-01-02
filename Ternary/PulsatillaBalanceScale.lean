import Ternary.PulsatillaBalanceGrow

/-! Pulling constants through a toll. -/
namespace Ternary.PulsatillaBalance
open Cycle Lift
set_option maxHeartbeats 24090000
set_option maxRecDepth 24096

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
theorem scale (t c : Nat) (f : Bits d → Nat) :
    toll t (fun u => c*f u)=c*toll t f := by
  unfold toll
  simp only [Nat.mul_left_comm (weight _ _) c,Marshjay.mul]

end Ternary.PulsatillaBalance
