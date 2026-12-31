import Ternary.DeltaShiftRows

/-! Alternate tilings at an arbitrary marked key. -/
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
def Fits (P : Floor) (f : P.Key → Box P.d) :=
  ∀ x, tally (P.keys.map f) x=1

def Pivot (P : Floor) (a : P.Key) :=
  ∀ p : Box P.d, ∃ g : P.Key → Box P.d, g a=p ∧ Fits P g

theorem tile (u : Side) {f g : P.Key → Box P.d} (h : Fits P f) (t : Fits P g) :
    ∀ x, tally ((both P.keys).map (decideAt u f g)) x=1 := by
  rintro ⟨i,x⟩
  erw [joined,count_join,DeltaRoots.count,DeltaRoots.count,h,t,
    Nat.mul_one,Nat.mul_one,DeltaRoots.complement]

theorem first : Pivot ForkBoard.unit () := by
  intro p
  exact ⟨fun _ => p,rfl,fun _ => rfl⟩

end Ternary.DeltaShift
