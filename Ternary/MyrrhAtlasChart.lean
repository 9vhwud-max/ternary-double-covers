import Ternary.MyrrhAtlasLocal

/-! Retiling the slots of either child. -/
namespace Ternary.MyrrhAtlas
open Cycle Lift
set_option maxHeartbeats 12280000
set_option maxRecDepth 12286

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
noncomputable def seat (g : P.Key → Nat) (A : Packet P k x) (v : Side)
    (t : Turns g A v) (p : Seat P) : Seat (mount P g) := by
  classical
  exact if m : p∈A.slots then
    ⟨add v p.live,reserve (P:=P) g x::p.zone.map (old (P:=P) g),
      distinct (P:=P) g x p.distinct,localCut g A v t p m⟩
    else ForkSeat.atKey _ (old (P:=P) g x)

variable {A : Packet P k x} {g : P.Key → Nat} {v : Side}

theorem zone (t : Turns g A v) {p : Seat P} (m : p∈A.slots) :
    (seat g A v t p).zone=reserve (P:=P) g x::p.zone.map (old (P:=P) g) := by
  simp [seat,m]

theorem live (t : Turns g A v) :
    boxes (A.slots.map (seat g A v t))=layer v (boxes A.slots) := by
  unfold boxes layer
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro p h
  simp [seat,h]
  rfl

end Ternary.MyrrhAtlas
