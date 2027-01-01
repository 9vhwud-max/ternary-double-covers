import Ternary.MyrrhPlacePush

/-! Reflecting an address and its restricted reserve. -/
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
theorem liftExtra {e : Slice P Q} {A : Packet P k x} {w : Q.Key}
    (a : w∈(push e A).extra) : ∃ z, z∈A.extra ∧ e.key z=w :=
  List.mem_map.mp a

theorem reflect {e : Slice P Q} {A : Packet P k x} {w : Q.Key}
    (a : route (push e A) i w) : ∃ z, route A i z ∧ e.key z=w := by
  obtain ⟨p,n,m⟩ := a
  change (A.slots.map (embed e))[i]?=some p at n
  rw [List.getElem?_map] at n
  cases t : A.slots[i]? with
  | none => simp [t] at n
  | some q =>
    simp [t] at n
    subst p
    rw [GroveSum.zone] at m
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
    exact ⟨z,⟨q,t,h⟩,rfl⟩

theorem limit {A : Packet P k x} (a : route A i y) : i<k := by
  obtain ⟨p,n,_⟩ := a
  have b : i<A.slots.length := by
    apply Nat.lt_of_not_ge
    intro h
    rw [List.getElem?_eq_none h] at n
    contradiction
  rwa [A.size] at b

end Ternary.MyrrhPlace
