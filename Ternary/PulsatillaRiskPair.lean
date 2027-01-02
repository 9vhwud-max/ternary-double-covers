import Ternary.PulsatillaRiskOne

/-! The total pair count after prefixing a side. -/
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
theorem pair (b : Box (d+1)) : pairs b=pairs b.2+isPair b.1 := by
  rw [pairs]
  cases b.1 <;> rfl

end Ternary.PulsatillaRisk
