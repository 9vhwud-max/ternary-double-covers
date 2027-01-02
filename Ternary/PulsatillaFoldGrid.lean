import Ternary.PulsatillaFoldLine

/-! Read the physical cube one coordinate at a time. -/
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
def readGrid (o : Bool) : {d : Nat} → Colors d → Bits d → (Point d → Nat) → Nat
  | 0,_,_,f => f ()
  | _+1,e,u,f =>
    dot (e 0) (u 0) o (fun a => readGrid o (cut e) (cut u) (fun x => f (a,x)))

theorem grid (o : Bool) (e : Colors d) (u : Bits d) (f g : Point d → Nat) :
    readGrid o e u (fun x => f x+g x)=readGrid o e u f+readGrid o e u g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [readGrid,ih,line]

end Ternary.PulsatillaFold
