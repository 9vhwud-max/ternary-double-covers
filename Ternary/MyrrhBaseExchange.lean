import Ternary.MyrrhColorRotation

/-! Recharting all the noncentral keys. -/
namespace Ternary.MyrrhBase
open Cycle Lift
set_option maxHeartbeats 12270000
set_option maxRecDepth 12276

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
def old (g : P.Key → Nat) (x : P.Key) : (mount P g).Key := (false,x)
def reserve (g : P.Key → Nat) (x : P.Key) : (mount P g).Key := (true,x)

theorem mix (g : P.Key → Nat) (Z : List P.Key) (v : Side)
    (a : ∀ y∈Z, side (g y) false=v) :
    (Z.map (old (P:=P) g)).map (mount P g).box=layer v (Z.map P.box) := by
  unfold layer
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro y m
  change add (side (g y) false) (P.box y)=add v (P.box y)
  rw [a y m]

theorem two (s : Side) (n : Nat) (p : Box r) (a : Fin 3) (u : Point r) :
    hit (add (side n true) p) (a,u)+hit (add (side n false) p) (a,u)=
    hit (add (DeltaRoots.flip s) p) (a,u)+hit (add s p) (a,u) := by
  simp only [DeltaRoots.read,←Nat.add_mul]
  rw [Nat.add_comm ((side n true).hit a), Nat.add_comm _ (s.hit a)]
  rw [MyrrhColor.sum,DeltaRoots.complement]

end Ternary.MyrrhBase
