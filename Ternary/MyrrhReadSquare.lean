import Ternary.MyrrhPrefixExistence

/-! The loss from two independent live children. -/
namespace Ternary.MyrrhRead
open Cycle Lift
set_option maxHeartbeats 12470000
set_option maxRecDepth 12476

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
open MyrrhSignal (Dial Issue Range Law Clue meter)
variable {D : Dial P} {T : Issue P k} {A : Packet P k x} {B : Packet P k y}
variable {E : Dial Q} {U : Issue Q k} {w v u : Q.Key}
open MyrrhWidth (west east wRoute eRoute wRange eRange wChange eChange join)
variable {S : P.Key → Bool}
open MyrrhCake (choose casesOf westEq eastEq)
open MyrrhStack (Flag Block cross)
open MyrrhCode (candidate)
open MyrrhChain (put)
open GroveReady (sumAt)
variable {α β : Type}
open MyrrhShelf (val score pair rows)
open MyrrhTraceback (count putSize)
open MyrrhPrefix (Audit series)
variable {a b c m n L H : Nat}
theorem square {r : Nat} (v : a≤b) (d : c*b≤c*a+r*b) :
    c*(b*b)≤c*(a*a)+(2*r)*(b*b) := by
  calc
    _ ≤ (c*a+r*b)*b := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ d
    _ = c*b*a+r*(b*b) := by rw [Nat.add_mul]; congr 1 <;> ac_rfl
    _ ≤ (c*a+r*b)*a+r*(b*b) := Nat.add_le_add_right (Nat.mul_le_mul_right a d) _
    _ ≤ c*(a*a)+r*(b*b)+r*(b*b) := by
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)) _) _
    _ = _ := by rw [Nat.two_mul,Nat.add_mul,Nat.add_assoc]

theorem mass (P : Floor) : 0<P.keys.length := by
  rw [P.len]
  exact Nat.pow_pos (by decide)

end Ternary.MyrrhRead
