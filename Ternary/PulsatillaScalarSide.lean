import Ternary.PulsatillaFoldGrid

/-! Moving a scalar past the three terms. -/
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
theorem right (v : Fin 3) (j o : Bool) (f : Fin 3 → Nat) (a : Nat) :
    dot v j o (fun i => f i*a)=dot v j o f*a := by
  simp only [dot,sum3,Nat.add_mul,Nat.mul_assoc]

end Ternary.PulsatillaScalar
