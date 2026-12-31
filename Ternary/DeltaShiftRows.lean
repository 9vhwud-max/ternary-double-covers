import Ternary.DeltaRootsCopies

/-! A row of keys at each letter of a binary index. -/
namespace Ternary.DeltaShift
open Cycle Lift
set_option maxHeartbeats 10010000
set_option maxRecDepth 10016

open ForkBoard (Floor)
open ForkCut (Extract)
open ForkSeat (Seat boxes)
open ForkOffer (Closed)
open ForkLetters (Clears Good)
open ForkProof (Room)
variable {α : Type} {n h k r s : Nat} {P : Floor}
open DeltaRoots (add layer main extra child flip)
def row (b : Bool) (U : List α) := U.map fun x => (b,x)
def both (U : List α) := row false U++row true U

theorem length (U : List α) : (both U).length=2*U.length := by
  simp [both,row,Nat.two_mul]

theorem inside {U : List α} {x : α} (b : Bool) (h : x∈U) : (b,x)∈both U := by
  cases b <;> simp [both,row,h]

def decideAt (u : Side) (f g : α → Box n) (z : Bool × α) : Box (n+1) :=
  if z.1 then add (flip u) (g z.2) else add u (f z.2)

theorem joined (u : Side) (f g : α → Box n) (U : List α) :
    (both U).map (decideAt u f g)=layer u (U.map f)++layer (flip u) (U.map g) := by
  simp [both,row,decideAt,layer,Function.comp_def]

end Ternary.DeltaShift
