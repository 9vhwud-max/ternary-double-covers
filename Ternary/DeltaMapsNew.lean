import Ternary.DeltaBeamSignal

/-! Each child gains precisely one label and one key. -/
namespace Ternary.DeltaMaps
open Cycle Lift
set_option maxHeartbeats 10050000
set_option maxRecDepth 10056

open ForkBoard (Floor)
open ForkCut (Extract)
open ForkSeat (Seat boxes)
open ForkOffer (Closed)
open ForkLetters (Clears Good)
open ForkProof (Room)
variable {α : Type} {n h k r s : Nat} {P : Floor}
open DeltaRoots (add layer main extra child flip)
open DeltaShift (Fits Pivot row both decideAt)
variable {a : P.Key} {g : P.Key → Box P.d}
open DeltaUnits (stair old fresh)
variable {f : P.Key → Nat} {p : Seat P}
open DeltaEntry (split)
open DeltaBeam (Regular signal)
variable {U V : List (Seat P)}
theorem branch (u : Fits P g) (v : g a=p.live) (e : Regular f h p) (b : Bool) :
    Regular (signal u f h) (h+1) (DeltaEntry.split u p v b) := by
  have d := DeltaBeam.lifted u h e
  have small : ∀ x∈p.zone.map (old u), signal u f h x≤h := d.low
  refine ⟨?_,?_,?_⟩
  · exact congrArg Nat.succ d.size
  · intro x m
    rcases List.mem_cons.mp m with rfl|q
    · exact Nat.le_refl _
    exact Nat.le_succ_of_le (small x q)
  intro x m y j w
  rcases List.mem_cons.mp m with rfl|q <;> rcases List.mem_cons.mp j with rfl|s
  · rfl
  · have t := small y s
    rw [DeltaBeam.right] at w
    omega
  · have t := small x q
    rw [DeltaBeam.right] at w
    omega
  exact d.separates x q y s w

end Ternary.DeltaMaps
