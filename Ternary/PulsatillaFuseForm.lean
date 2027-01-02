import Ternary.PulsatillaFuseEdges

/-! A single possible exception activates a second state. -/
namespace Ternary.PulsatillaFuse
open Cycle Lift
set_option maxHeartbeats 24000000
set_option maxRecDepth 24006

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
theorem form (v : Fin 3) (j : Bool) (s : Side) :
    (¬allowed v j s ∧ straight v j s=0 ∧ spur v j s=0) ∨
    (allowed v j s ∧ marked j s=0 ∧ straight v j s=1 ∧ spur v j s=0) ∨
    (allowed v j s ∧ marked j s=1 ∧ straight v j s=0 ∧ spur v j s=1) := by
  cases s with
  | one a | omitOne a => simp only [allowed]; revert v j a; decide

end Ternary.PulsatillaFuse
