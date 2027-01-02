import Ternary.PulsatillaScalarSide

/-! Homogeneity in the physical point table. -/
namespace Ternary.PulsatillaScalar
open Cycle Lift
set_option maxHeartbeats 23890000
set_option maxRecDepth 23896

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
open PulsatillaFold
theorem cube (o : Bool) (e : Colors d) (u : Bits d) (f : Point d → Nat) (x : Nat) :
    readGrid o e u (fun t => f t*x)=readGrid o e u f*x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [readGrid,ih,right]

end Ternary.PulsatillaScalar
