import Ternary.MyrrhSignalLaw

/-! The unit dial and three additive counters at a new node. -/
namespace Ternary.MyrrhSignal
open Cycle Lift
set_option maxHeartbeats 12340000
set_option maxRecDepth 12346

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
open MyrrhPlace (route push)
open MyrrhCrown (node fork steps)
variable {d F : Nat}
def start : Dial ForkBoard.unit := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩

def single : Issue ForkBoard.unit 1 :=
  ⟨fun _ => true,fun x _ => MyrrhSeed.leaf _ x⟩

theorem base : Law start single 0 where
  ranges := by
    intro x p
    constructor <;> intro y m <;> cases m
  same := fun _ _ _ _ _ _ _ _ _ => rfl

def meter (D : Dial P) (k R j : Nat) : Dial (node P D.c) where
  c := fun w => (if w.1 then 1 else 0)+D.c w.2.1+D.c w.2.2
  f := fun w => (if w.1 then j else 0)+
    R*(D.c w.2.1+D.c w.2.2)+D.f w.2.1+D.f w.2.2
  b := fun w => D.c w.2.1+D.b w.2.1+k*D.c w.2.2+D.b w.2.2

theorem crown (D : Dial P) (k R j : Nat) (x y : P.Key) :
    (meter D k R j).c (true,x,y)=(meter D k R j).c (false,x,y)+1 ∧
    (meter D k R j).f (true,x,y)=(meter D k R j).f (false,x,y)+j ∧
    (meter D k R j).b (true,x,y)=(meter D k R j).b (false,x,y) := by
  simp [meter,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

end Ternary.MyrrhSignal
