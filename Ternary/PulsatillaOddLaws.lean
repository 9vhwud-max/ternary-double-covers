import Ternary.PulsatillaOddFare

/-! Three ways to change an integer reading. -/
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
theorem laws (x : Nat) :
    fare (3*x)=fare x ∧ fare (2*x)=2*(x%2) ∧ fare (4*x)=0 := by
  unfold fare
  grind

end Ternary.PulsatillaOdd
