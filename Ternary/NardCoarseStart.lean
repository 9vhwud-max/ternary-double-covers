import Ternary.NardCoarseLayer

/-! Reserving an interval for future shallow events. -/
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
theorem fresh (h : Law D T F) (e : Nat) :
    Layer (start D e) T (fun _ => true) (fun _ => 0) (F+e) e 0 where
  law := by
    constructor
    · intro x p
      refine ⟨(h.ranges x p).next,?_,(h.ranges x p).address⟩
      intro z t
      have a := (h.ranges x p).first z t
      rw [gap h p t]
      change D.f x+e*D.c x<_ ∧ _≤D.f x+e*D.c x+_
      omega
    · intro x y z p q t u r v
      apply h.same x y z p q t u _ v
      have a := gap h p t e
      have b := gap h q u e
      change D.f x+e*D.c x=D.f y+e*D.c y at r
      omega
  active := by intros; rfl
  range := by
    intro x p z t
    refine Or.inr ⟨rfl,?_,rfl⟩
    have a := (h.ranges x p).first z t
    rw [gap h p t]
    change D.f x+e*D.c x+e<_
    omega

end Ternary.NardCoarse
