import Ternary.DeltaRootsFaces

/-! Lifting a list of tail boxes on one side. -/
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
def add (u : Side) (p : Box n) : Box (n+1) := (u,p)
def layer (u : Side) (V : List (Box n)) : List (Box (n+1)) := V.map (add u)

theorem read (u : Side) (p : Box n) (i : Fin 3) (x : Point n) :
    hit (add u p) (i,x)=u.hit i*hit p x := rfl

theorem length (u : Side) (V : List (Box n)) : (layer u V).length=V.length :=
  List.length_map _

theorem count (u : Side) (V : List (Box n)) (i : Fin 3) (x : Point n) :
    tally (layer u V) (i,x)=u.hit i*tally V x := by
  induction V with
  | nil => simp [layer,tally]
  | cons p V ih =>
    change hit (add u p) (i,x)+tally (layer u V) (i,x)=_*(hit p x+tally V x)
    rw [read,ih,Nat.mul_add]

end Ternary.DeltaRoots
