import Ternary.MyrrhSealAnchors

/-! Assembling both rows with only one additional pivot cell. -/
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
noncomputable def combine {g : P.Key → Nat} {A B : Packet P k x}
    (d : ∀ y∈A.extra, y∉B.extra)
    (t : Turns g A (arm (g x) 1)) (u : Turns g B (arm (g x) 2)) :
    Packet (mount P g) (2*k) (old (P:=P) g x) where
  extra := reserve (P:=P) g x::(A.extra++B.extra).map (old (P:=P) g)
  slots := A.slots.map (seat g A _ t)++B.slots.map (seat g B _ u)
  size := by rw [List.length_append,List.length_map,List.length_map,A.size,B.size,Nat.two_mul]
  pos := Nat.mul_pos (by decide) A.pos
  clean := MyrrhTilt.unionClean g A B d
  anchor := by
    intro p m
    exact (List.mem_append.mp m).elim (root t) (root u)
  reserve := by
    intro p m
    rcases List.mem_append.mp m with a|a
    · exact inside t (fun _ h => List.mem_append_left _ h) a
    exact inside u (fun _ h => List.mem_append_right _ h) a
  trade := MyrrhTilt.tilt t u

end Ternary.MyrrhSeal
