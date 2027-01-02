import Ternary.PulsatillaTiltExact

/-! Add the contributions of all occurrences. -/
namespace Ternary.PulsatillaArea
open Cycle Lift
set_option maxHeartbeats 24140000
set_option maxRecDepth 24146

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
theorem swap (t : Nat) (e : Colors d) (L : List (Box d)) :
    toll t (fun u => total L (ticket e u))=total L (outer t e) := by
  induction L with
  | nil => simp [toll,Marshjay.const]
  | cons b L ih =>
    simp only [total_cons,PulsatillaCut.join,ih]
    rfl

end Ternary.PulsatillaArea
