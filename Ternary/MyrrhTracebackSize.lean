import Ternary.MyrrhShelfPair

/-! Cardinalities of candidates and transverse replica counts. -/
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
theorem nodeSize (D : Dial P) :
    (node P D.c).keys.length=2*(P.keys.length*P.keys.length) :=
  (DeltaShift.length (tensor P P).keys).trans (congrArg (2*·) (GroveForest.cells P P))

theorem putSize (D : Dial P) (Q : Floor) :
    (tensor (node P D.c) Q).keys.length=2*(P.keys.length*P.keys.length)*Q.keys.length := by
  rw [GroveForest.cells,nodeSize D]

theorem across (U : Issue Q k) (A : List α) :
    sumAt (fun _ : α => sumAt (fun w => val (U.live w)) Q.keys) A=
      A.length*score U :=
  (GroveReady.constant (k:=score U) (fun _ _ => rfl)).trans (Nat.mul_comm _ _)

theorem along (T : Issue P k) (V : List β) :
    sumAt (fun a : P.Key × P.Key => sumAt (fun _ : β =>
      val (T.live a.1 && T.live a.2)) V) (rect P.keys P.keys)=
    (score T*score T)*V.length := by
  have e (t : Bool) : sumAt (fun _ : β => val t) V=V.length*val t :=
    (GroveReady.constant (k:=val t) (fun _ _ => rfl)).trans (Nat.mul_comm _ _)
  simp only [e,BraidBranch.scale,pair]
  exact Nat.mul_comm _ _

end Ternary.MyrrhTraceback
