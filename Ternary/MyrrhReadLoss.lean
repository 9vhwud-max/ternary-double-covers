import Ternary.MyrrhReadSquare

/-! One extra failure probability per level. -/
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
theorem fuse {A B X Y z : Nat} (p : 0<B) (v : A≤B)
    (h : c*B≤c*A+z*B) (e : c*B*Y+A*X=c*A*X) :
    c*X≤c*Y+(z+1)*X := by
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = c*B*X := by ac_rfl
    _ ≤ (c*A+z*B)*X := Nat.mul_le_mul_right _ h
    _ = c*B*Y+A*X+z*B*X := by rw [Nat.add_mul,e]
    _ ≤ c*B*Y+B*X+z*B*X :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right X v) _) _
    _ = _ := by
      rw [Nat.add_mul,Nat.one_mul]
      simp only [Nat.mul_add]
      ac_rfl

theorem loss {U : Issue Q (2*k)} (h : Audit T U R)
    (d : 2^R*P.keys.length≤2^R*score T+r*P.keys.length) :
    2^R*Q.keys.length≤2^R*score U+(2*r+1)*Q.keys.length :=
  fuse (Nat.mul_pos (mass P) (mass P))
    (Nat.mul_le_mul (MyrrhShelf.top T) (MyrrhShelf.top T))
    (square (MyrrhShelf.top T) d) h.2

end Ternary.MyrrhRead
