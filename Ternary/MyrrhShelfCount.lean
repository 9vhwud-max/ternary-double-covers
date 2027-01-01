import Ternary.MyrrhChainStep

/-! Live keys and the empty initial list. -/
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
def val (t : Bool) : Nat := if t then 1 else 0

def score (T : Issue P k) : Nat := sumAt (fun x => val (T.live x)) P.keys

theorem top (T : Issue P k) : score T≤P.keys.length := by
  have h : ∀ A : List P.Key, sumAt (fun x => val (T.live x)) A≤A.length := by
    intro A
    induction A with
    | nil => exact Nat.le_refl 0
    | cons x A ih =>
      rw [GroveReady.cons,List.length_cons]
      have e : val (T.live x)≤1 := by cases T.live x <;> decide
      omega
  exact h _

theorem empty (T : Issue P k) (t : ∀ x, T.live x=false) : score T=0 :=
  (GroveReady.constant (k:=0) (g:=fun x => val (T.live x))
    (L:=P.keys) (fun x _ => by rw [t]; rfl)).trans (Nat.zero_mul _)

end Ternary.MyrrhShelf
