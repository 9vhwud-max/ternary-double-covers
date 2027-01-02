import Ternary.PulsatillaSignalLetter

/-! Every letter sum represents one modulo four. -/
namespace Ternary.PulsatillaSignal
open Cycle Lift
set_option maxHeartbeats 23860000
set_option maxRecDepth 23866

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
theorem mass (v : Fin 3) (j o : Bool) (x : Nat) :
    dot v j o (fun _ => x)=(if j then 5 else 1)*x := by
  have h : sum3 (token v j o)=(if j then 5 else 1) := by revert v j o; decide
  rw [←h]
  simp only [dot,sum3,Nat.add_mul]

end Ternary.PulsatillaSignal
