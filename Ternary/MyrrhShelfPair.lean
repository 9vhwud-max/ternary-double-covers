import Ternary.MyrrhShelfCount

/-! Conjunction and the two bit values. -/
namespace Ternary.MyrrhShelf
open Cycle Lift
set_option maxHeartbeats 12440000
set_option maxRecDepth 12446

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
theorem pair (T : Issue P k) :
    sumAt (fun z : P.Key × P.Key => val (T.live z.1 && T.live z.2))
      (rect P.keys P.keys)=score T*score T := by
  have f : ∀ a b, val (a && b)=val a*val b := by decide
  rw [BraidBranch.rectSum]
  simp only [f,BraidBranch.scale]
  unfold score
  have h (w : P.Key) :
      val (T.live w)*sumAt (fun t => val (T.live t)) P.keys=
      sumAt (fun t => val (T.live t)) P.keys*val (T.live w) := Nat.mul_comm _ _
  simp only [h,BraidBranch.scale]

theorem rows (M : List α) (f : Bool × α → Nat) :
    sumAt f (DeltaShift.both M)=sumAt (fun z => f (false,z)) M+
      sumAt (fun z => f (true,z)) M := by
  simp only [sumAt,DeltaShift.both,DeltaShift.row,List.map_append,List.sum_append,
    List.map_map,Function.comp_def]

end Ternary.MyrrhShelf
