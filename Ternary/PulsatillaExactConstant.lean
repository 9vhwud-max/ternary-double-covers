import Ternary.PulsatillaProductList

/-! A constant retains its residue in all dimensions. -/
namespace Ternary.PulsatillaExact
open Cycle Lift
set_option maxHeartbeats 23910000
set_option maxRecDepth 23916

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
theorem constant (o : Bool) (e : Colors d) (u : Bits d) (r : Nat) :
    readGrid o e u (fun _ => r)%4=r%4 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [readGrid,PulsatillaSignal.mass]
    have h := ih (cut e) (cut u)
    split <;> omega

end Ternary.PulsatillaExact
