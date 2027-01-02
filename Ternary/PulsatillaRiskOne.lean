import Ternary.PulsatillaHitsToll

/-! The exceptional part of the first moment. -/
namespace Ternary.PulsatillaRisk
open Cycle Lift
set_option maxHeartbeats 24120000
set_option maxRecDepth 24126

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
theorem one (v : Fin 3) (s : Side) (x p : Nat) :
    straight v false s*((p+1)*x+2*p)+
      (straight v true s*((p+1)*(x+2)+2*p)+spur v true s*(x+2)) =
    copies v s*((p+isPair s+1)*(slope v s+x)+2*(p+isPair s)) := by
  cases s with
  | one a | omitOne a =>
    by_cases h : a=v <;> simp [straight,copies,slope,h,spur,isPair] <;> grind

end Ternary.PulsatillaRisk
