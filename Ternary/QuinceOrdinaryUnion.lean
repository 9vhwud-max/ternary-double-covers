import Ternary.QuinceOrdinaryPart

/-! Splitting the ordinary trace at its first bit. -/
namespace Ternary.QuinceOrdinary
open Cycle Lift
set_option maxHeartbeats 24250000
set_option maxRecDepth 24256

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaMatch (width fuel pinned copies)
open PulsatillaOffset (cap)
open PulsatillaCredit (reservoir loss)
open QuinceVertex
theorem union (e : Colors (d+1)) (b : Box (d+1)) :
    area (face e b)=ways (e 0) b.1*area (face (cut e) b.2) := by
  rw [area]
  simp only [part,Marshjay.mul,←Nat.add_mul,QuinceVertex.weight]

end Ternary.QuinceOrdinary
