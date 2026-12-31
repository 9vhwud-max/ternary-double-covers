import Ternary.DeltaUnitsFloor

/-! Retain the ability to put any prescribed box at the distinguished key. -/
namespace Ternary.DeltaUnits
open Cycle Lift
set_option maxHeartbeats 10020000
set_option maxRecDepth 10026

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
theorem pivot (u : Fits P g) (v : Pivot P a) :
    Pivot (stair P g u) (old u a) := by
  change ∀ p : Box (P.d+1), _
  rintro ⟨i,p⟩
  obtain ⟨b,e,w⟩ := v p
  refine ⟨decideAt i b b,?_,DeltaShift.tile i w w⟩
  change add i (b a)=_
  rw [e]
  rfl

theorem rows (u : Fits P g) (Z : List P.Key) :
    (Z.map (old u)).map (stair P g u).box=layer main (Z.map P.box) := by
  rw [List.map_map,layer,List.map_map]
  rfl

theorem distinct (u : Fits P g) {Z : List P.Key} (v : Z.Nodup) :
    (Z.map (old u)).Nodup := by
  exact List.Pairwise.map (old u) (fun _ _ h t => h (Prod.mk.inj t).2) v

theorem clash (u : Fits P g) (x : P.Key) (Z : List P.Key) :
    fresh u x∉Z.map (old u) := by
  intro t
  obtain ⟨y,_,e⟩ := List.mem_map.mp t
  have z : false=true := (Prod.mk.inj e).1
  cases z

end Ternary.DeltaUnits
