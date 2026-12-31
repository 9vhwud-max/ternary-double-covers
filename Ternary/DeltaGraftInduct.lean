import Ternary.DeltaGraftUniform

/-! Adaptive binary forks with exact zone size at all depths. -/
namespace Ternary.DeltaGraft
open Cycle Lift
set_option maxHeartbeats 10090000
set_option maxRecDepth 10096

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
open DeltaMaps (card)
open DeltaField (Row)
theorem seed : Tree 0 := by
  refine ⟨ForkBoard.unit,(),fun _ => 0,[ForkSeat.atKey ForkBoard.unit ()],
    DeltaShift.first,?_,fun _ => Nat.le_refl _,?_,DeltaChild.beginAt,rfl,rfl⟩
  · intro x
    cases x
    exact iff_of_true rfl rfl
  intro p m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨rfl,fun _ _ => Nat.le_refl _,?_⟩
  intro x _ y _ _
  cases x
  cases y
  rfl

theorem trees (h : Nat) : Tree h := by
  induction h with
  | zero => exact seed
  | succ h ih =>
    apply finish
    have t := DeltaField.run (start ih)
    rw [Nat.zero_add,Nat.mul_comm,←Nat.pow_succ] at t
    exact t

end Ternary.DeltaGraft
