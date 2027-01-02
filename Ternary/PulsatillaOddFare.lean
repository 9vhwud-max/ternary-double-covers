import Ternary.PulsatillaExactTally

/-! Cyclic distance from zero among four residues. -/
namespace Ternary.PulsatillaOdd
open Cycle Lift
set_option maxHeartbeats 23920000
set_option maxRecDepth 23926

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
def fare (x : Nat) := if x%2=1 then 1 else x%4

theorem sub (x y : Nat) : fare (x+y)≤fare x+fare y := by
  unfold fare
  grind

end Ternary.PulsatillaOdd
