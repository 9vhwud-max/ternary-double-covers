import Ternary.MyrrhSeedRoutes

/-! Transport of anchored rows through a product slice. -/
namespace Ternary.MyrrhPlace
open Cycle Lift
set_option maxHeartbeats 12250000
set_option maxRecDepth 12256

open ForkBoard (Floor tensor)
open ForkCells (rect)
open ForkSeat (Seat boxes)
open ForkChart (Trade)
open GrovePath (Entry Sound Move)
open GroveSeed (Slice)
open GroveSum (embed)
open DeltaRoots (add layer)
variable {P Q : Floor} {k r h R j i : Nat}
variable {x y z : P.Key}
open MyrrhSeed (Packet)
def push (e : Slice P Q) (A : Packet P k x) : Packet Q k (e.key x) where
  extra := A.extra.map e.key
  slots := A.slots.map (embed e)
  size := (List.length_map _).trans A.size
  pos := A.pos
  clean := GroveSpine.inject _ A.clean e.inj
  anchor := by
    intro p u
    obtain ⟨q,t,rfl⟩ := List.mem_map.mp u
    exact List.mem_map.mpr ⟨x,A.anchor q t,rfl⟩
  reserve := by
    intro p u z m
    obtain ⟨q,t,rfl⟩ := List.mem_map.mp u
    rw [GroveSum.zone] at m
    obtain ⟨v,w,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨v,A.reserve q t v w,rfl⟩
  trade := by
    rw [GroveSum.list]
    exact GroveSum.transport e A.trade

def route (A : Packet P k x) (i : Nat) (y : P.Key) :=
  ∃ p, A.slots[i]?=some p ∧ y∈p.zone

end Ternary.MyrrhPlace
