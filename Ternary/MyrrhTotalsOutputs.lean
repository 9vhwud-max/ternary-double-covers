import Ternary.MyrrhTotalsMajority

/-! Stop inactive rows and count the exact output total. -/
namespace Ternary.MyrrhTotals
open Cycle Lift
set_option maxHeartbeats 12490000
set_option maxRecDepth 12496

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
open MyrrhShelf (val score)
open GroveReady (sumAt)
open GroveStage (Short Aligned)
open GrovePath (quiet silent)
variable {m n : Nat}
def showAt (T : Issue P k) (x : P.Key) : Entry P :=
  if p : T.live x=true then MyrrhSeed.row (T.give x p) else quiet P x

theorem real (T : Issue P k) (x : P.Key) : Sound x (showAt T x) := by
  unfold showAt
  split
  · exact MyrrhSeed.sound _
  exact silent _ _

theorem length (T : Issue P k) (x : P.Key) :
    (showAt T x).slots.length=k*val (T.live x) := by
  cases e : T.live x
  · simp [showAt,e,quiet,val]
  simp [showAt,e,MyrrhSeed.row,val,(T.give x e).size]

theorem total (T : Issue P k) :
    sumAt (fun x => (showAt T x).slots.length) P.keys=k*score T := by
  simp only [length,BraidBranch.scale,score]

end Ternary.MyrrhTotals
