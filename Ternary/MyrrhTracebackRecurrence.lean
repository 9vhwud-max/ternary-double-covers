import Ternary.MyrrhTracebackSize

/-! Exact count under rejection without fall-through. -/
namespace Ternary.MyrrhTraceback
open Cycle Lift
set_option maxHeartbeats 12450000
set_option maxRecDepth 12456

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
theorem count (a : Law D T F) (U : Issue Q (2*k)) :
    score (put a U)=score T*score T*Q.keys.length+P.keys.length*P.keys.length*score U := by
  let M := rect P.keys P.keys
  let f (z : (Bool × P.Key × P.Key) × Q.Key) := val ((put a U).live z)
  change sumAt f (rect (DeltaShift.both M) Q.keys)=_
  rw [BraidBranch.rectSum,rows]
  change sumAt (fun z : P.Key × P.Key =>
    sumAt (fun w => val ((put a U).live ((false,z.1,z.2),w))) Q.keys) M+
    sumAt (fun z : P.Key × P.Key =>
    sumAt (fun w => val ((put a U).live ((true,z.1,z.2),w))) Q.keys) M=_
  simp only [MyrrhChain.off,MyrrhChain.on]
  rw [across,show M.length=P.keys.length*P.keys.length from ForkCells.length _ _]
  exact congrArg (·+P.keys.length*P.keys.length*score U) (along T Q.keys)

end Ternary.MyrrhTraceback
