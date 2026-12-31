import Ternary.ReefLadderUpper

/-! Complementary ternary sides and the three pair choices. -/
namespace Ternary.DeltaRoots
open Cycle Lift
set_option maxHeartbeats 10000000
set_option maxRecDepth 10006

open ForkBoard (Floor)
open ForkCut (Extract)
open ForkSeat (Seat boxes)
open ForkOffer (Closed)
open ForkLetters (Clears Good)
open ForkProof (Room)
variable {α : Type} {n h k r s : Nat} {P : Floor}
def flip : Side → Side
  | .one i => .omitOne i
  | .omitOne i => .one i

theorem complement (u : Side) (i : Fin 3) :
    u.hit i+(flip u).hit i=1 := by
  cases u with
  | one j | omitOne j => by_cases w : i=j <;> simp [flip,Side.hit,w]

def main : Side := .omitOne 2
def extra : Side := .one 2
def child (b : Bool) : Side := .omitOne (if b then 1 else 0)

theorem total (i : Fin 3) : main.hit i+extra.hit i=1 :=
  complement main i

theorem branch : ∀ i : Fin 3,
    (child false).hit i+(child true).hit i=main.hit i+2*extra.hit i := by decide

theorem slice : ∀ (b : Bool) (i : Fin 3),
    (child b).hit i+(flip (child b)).hit i=main.hit i+extra.hit i := by
  intro b i
  rw [complement,total]

end Ternary.DeltaRoots
