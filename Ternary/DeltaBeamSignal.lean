import Ternary.DeltaBeamRegular

/-! One new label for the entire new portion of the board. -/
namespace Ternary.DeltaBeam
open Cycle Lift
set_option maxHeartbeats 10040000
set_option maxRecDepth 10046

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
theorem clear (u : Fits P g) (h : Nat) (c : Clears f a) :
    Clears (signal u f h) (old u a) := by
  rintro ⟨b,x⟩
  cases b
  · change f x=0 ↔ (false,x)=(false,a)
    rw [c,Prod.mk.injEq]
    simp
  change h+1=0 ↔ (true,x)=(false,a)
  simp

theorem bound (u : Fits P g) (v : ∀ x, f x≤h+1) :
    ∀ z, signal u f h z≤h+1 := by
  rintro ⟨b,x⟩
  cases b
  · exact v x
  exact Nat.le_refl _

theorem lifted (u : Fits P g) (h : Nat) (e : Regular f k p) :
    Regular (signal u f h) k (DeltaEntry.lift u p) := by
  refine ⟨?_,?_,?_⟩
  · exact (List.length_map _).trans e.size
  · intro z m
    obtain ⟨x,q,rfl⟩ := List.mem_map.mp m
    exact e.low x q
  intro z m t j w
  obtain ⟨x,q,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp j
  exact congrArg (old u) (e.separates x q y l w)

end Ternary.DeltaBeam
