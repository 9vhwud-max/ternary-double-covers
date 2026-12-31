import Ternary.DeltaGraftInduct

/-! An unrestricted family of rooms with logarithmic alphabet. -/
namespace Ternary.DeltaScore
open Cycle Lift
set_option maxHeartbeats 10100000
set_option maxRecDepth 10106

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
theorem exactRoom (h : Nat) : ∃ D : Room (2^h) (h+1),
    D.board.d+1=2^h ∧ D.rest=[] ∧ ∀ p∈D.seats, p.zone.length=h+1 := by
  obtain ⟨P,a,f,U,_,s,t,v,c,l,m⟩ := DeltaGraft.trees h
  refine ⟨⟨P,a,f,U,[],l,s,fun x => Nat.lt_succ_of_le (t x),
    fun p q => DeltaBeam.good (v p q),?_⟩,m,rfl,fun p q => (v p q).size⟩
  rw [List.append_nil]
  exact c

theorem room (h : Nat) : Nonempty (Room (2^h) (h+1)) := by
  obtain ⟨D,_⟩ := exactRoom h
  exact ⟨D⟩

end Ternary.DeltaScore
