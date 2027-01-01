import Ternary.MyrrhPrefixIdentity

/-! A stack with its exact count at every length. -/
namespace Ternary.MyrrhPrefix
open Cycle Lift
set_option maxHeartbeats 12460000
set_option maxRecDepth 12466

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
theorem series (a : Law D T F) (R i : Nat) (s : i≤R) :
    ∃ Q : Floor, ∃ E : Dial Q, ∃ U : Issue Q (2*k),
      Block E U (R+F) R i ∧ Audit T U i := by
  induction i with
  | zero =>
    obtain ⟨U,b,h⟩ := MyrrhStack.vacant MyrrhSignal.start (2*k) (R+F) R
    refine ⟨_,_,U,b,?_,?_⟩
    · exact (Nat.zero_mul _).symm
    rw [MyrrhShelf.empty U h,Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul]
  | succ i ih =>
    obtain ⟨Q,E,U,b,h⟩ := ih (Nat.le_of_lt s)
    exact ⟨_,_,_,MyrrhChain.step a b s,extend a h⟩

end Ternary.MyrrhPrefix
