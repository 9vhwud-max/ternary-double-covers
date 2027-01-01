import Ternary.MyrrhTiltUnion

/-! All transported windows stay inside the common reserve. -/
namespace Ternary.MyrrhSeal
open Cycle Lift
set_option maxHeartbeats 12300000
set_option maxRecDepth 12306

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
open MyrrhColor (mount side arm head)
open MyrrhBase (old reserve)
open MyrrhAtlas (Turns seat)
variable {g : P.Key → Nat} {A B : Packet P k x} {v : Side}

theorem root (t : Turns g A v)
    {p : Seat (mount P g)} (m : p∈A.slots.map (seat g A v t)) :
    old (P:=P) g x∈p.zone := by
  obtain ⟨q,e,rfl⟩ := List.mem_map.mp m
  rw [MyrrhAtlas.zone t e]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,A.anchor q e,rfl⟩)

theorem inside (t : Turns g A v) {U : List P.Key}
    (h : ∀ z∈A.extra, z∈U)
    {p : Seat (mount P g)} (m : p∈A.slots.map (seat g A v t))
    (z : (mount P g).Key) (e : z∈p.zone) :
    z∈old (P:=P) g x::reserve (P:=P) g x::U.map (old (P:=P) g) := by
  obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
  rw [MyrrhAtlas.zone t n] at e
  rcases List.mem_cons.mp e with rfl|a
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp a
  rcases List.mem_cons.mp (A.reserve q n y l) with rfl|b
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,h y b,rfl⟩))

end Ternary.MyrrhSeal
