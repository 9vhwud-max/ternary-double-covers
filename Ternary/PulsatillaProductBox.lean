import Ternary.PulsatillaScalarCube

/-! Factoring a query over the sides of a box. -/
namespace Ternary.PulsatillaProduct
open Cycle Lift
set_option maxHeartbeats 23900000
set_option maxRecDepth 23906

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
def scan (o : Bool) : {d : Nat} → Colors d → Bits d → Box d → Nat
  | 0,_,_,_ => 1
  | _+1,e,u,b => localRead (e 0) (u 0) o b.1 * scan o (cut e) (cut u) b.2

theorem single (o : Bool) (e : Colors d) (u : Bits d) (b : Box d) :
    readGrid o e u (hit b)=scan o e u b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [readGrid,scan]
    simp only [hit, Nat.mul_comm (b.1.hit _),cube,ih]
    unfold localRead
    rw [←right]
    simp only [Nat.mul_comm]

end Ternary.PulsatillaProduct
