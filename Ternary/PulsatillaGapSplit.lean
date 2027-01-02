import Ternary.PulsatillaOffsetOffset

/-! Equality at the quadratic cap. -/
namespace Ternary.PulsatillaGap
open Cycle Lift
set_option maxHeartbeats 24180000
set_option maxRecDepth 24186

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
theorem split (e : Colors d) (b : Box d) :
    PulsatillaOffset.error e b=0 ↔ 2*pairs b=d+2 ∧ width e b=0 := by
  simp only [PulsatillaOffset.error,Nat.add_eq_zero_iff,Nat.pow_eq_zero,
    Nat.mul_eq_zero,PulsatillaUpper.close]
  grind

end Ternary.PulsatillaGap
