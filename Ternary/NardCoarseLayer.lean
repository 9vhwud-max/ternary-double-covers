import Ternary.CitrineLeafCovers

/-! A shallow event is identifiable, a deep one preserves eligibility. -/
namespace Ternary.NardCoarse
open Cycle Lift
set_option maxHeartbeats 13460000
set_option maxRecDepth 13466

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
open MyrrhCode (candidate)
open MyrrhChain (put)
open GroveReady (sumAt)
variable {α β : Type}
open MyrrhShelf (val score)
variable {g : P.Key → Nat} {e l L M a b c m n s H : Nat}
structure Layer (D : Dial P) (T : Issue P k) (S : P.Key → Bool)
    (g : P.Key → Nat) (F e l : Nat) : Prop where
  law : Law D T F
  active : ∀ x, T.live x=true → S x=true
  range : ∀ x p z, z∈(T.give x p).extra →
    (g z=g x+1 ∧ D.f z≤D.f x+l) ∨
    (g z=g x ∧ D.f x+e<D.f z ∧ S z=true)

def start (D : Dial P) (e : Nat) : Dial P :=
  { D with f := fun x => D.f x+e*D.c x }

theorem gap (h : Law D T F) (p : T.live x=true)
    (t : z∈(T.give x p).extra) (e : Nat) :
    (start D e).f z=(D.f z+e*D.c x)+e := by
  simp only [start,(h.ranges x p).next z t,Nat.mul_succ,Nat.add_assoc]

end Ternary.NardCoarse
