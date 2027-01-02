import Ternary.PulsatillaSeatOuter

/-! The slope contribution of one ordinary side. -/
namespace Ternary.PulsatillaHits
open Cycle Lift
set_option maxHeartbeats 24110000
set_option maxRecDepth 24116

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
theorem step (v : Fin 3) (s : Side) (x : Nat) :
    straight v false s*x+straight v true s*(x+2)=copies v s*(slope v s+x) := by
  cases s with
  | one a | omitOne a =>
    by_cases h : a=v <;> simp [straight,copies,slope,h] <;> omega

end Ternary.PulsatillaHits
