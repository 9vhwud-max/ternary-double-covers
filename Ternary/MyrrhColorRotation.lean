import Ternary.MyrrhColorHead

/-! The inexpensive ternary rotation. -/
namespace Ternary.MyrrhColor
open Cycle Lift
set_option maxHeartbeats 12260000
set_option maxRecDepth 12266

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
def mount (P : Floor) (g : P.Key → Nat) : Floor where
  d := P.d+1
  Key := Bool × P.Key
  keys := DeltaShift.both P.keys
  box := stem P g
  all := fun w => DeltaShift.inside _ (P.all w.2)
  len := by rw [DeltaShift.length,P.len,Nat.pow_succ,Nat.mul_comm]
  tile := by
    rintro ⟨a,u⟩
    exact (pieces (P:=P) g a u P.keys).trans (P.tile u)

def arm (v j : Nat) := Side.omitOne (ink (v+j))

theorem rotation (a : Fin 3) (v : Nat) :
    (arm v 1).hit a+(arm v 2).hit a =
       (side v false).hit a+2*(side v true).hit a := by
  simp only [arm,side,ink,Side.hit,Bool.false_eq_true,↓reduceIte,Fin.ext_iff]
  split <;> split <;> split <;> omega

end Ternary.MyrrhColor
