import Ternary.PulsatillaTotalAcross

/-! Addition before taking a signed reading. -/
namespace Ternary.PulsatillaFold
open Cycle Lift
set_option maxHeartbeats 23880000
set_option maxRecDepth 23886

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
theorem line (v : Fin 3) (j o : Bool) (f g : Fin 3 → Nat) :
    dot v j o (fun a => f a+g a)=dot v j o f+dot v j o g := by
  simp only [dot,sum3,Nat.mul_add]
  omega

end Ternary.PulsatillaFold
