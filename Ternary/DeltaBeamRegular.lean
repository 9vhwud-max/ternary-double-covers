import Ternary.DeltaEntryPair

/-! Sized zones with an individually injective small label. -/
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
structure Regular (f : P.Key → Nat) (h : Nat) (p : Seat P) : Prop where
  size : p.zone.length=h+1
  low : ∀ x∈p.zone, f x≤h
  separates : ∀ x∈p.zone, ∀ y∈p.zone, f x=f y → x=y

theorem good (e : Regular f h p) : Good f p := by
  refine ⟨?_,e.separates⟩
  intro x m
  have z := e.low x m
  rw [e.size]
  omega

def signal (u : Fits P g) (f : P.Key → Nat) (h : Nat) (z : (stair P g u).Key) :=
  if z.1 then h+1 else f z.2

theorem left (u : Fits P g) (f : P.Key → Nat) (h : Nat) (x : P.Key) :
    signal u f h (old u x)=f x := rfl

theorem right (u : Fits P g) (f : P.Key → Nat) (h : Nat) (x : P.Key) :
    signal u f h (fresh u x)=h+1 := rfl

end Ternary.DeltaBeam
