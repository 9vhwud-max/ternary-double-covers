import Ternary.NardShiftTiming

/-! Delayed timings preserve both decoding conditions. -/
namespace Ternary.NardShift
open Cycle Lift
set_option maxHeartbeats 13470000
set_option maxRecDepth 13476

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
open NardCoarse (Layer)
theorem recover (a : Layer D T S g F e l) (b : l+l≤e) (c : e≤F) :
    Law (delay D g l) T F where
  ranges := fun x p =>
    ⟨(a.law.ranges x p).next,fun _ t => interval a p t b c,(a.law.ranges x p).address⟩
  same := by
    intro x y z p q t u r v
    apply a.law.same x y z p q t u _ v
    change D.f x+l*g x=D.f y+l*g y at r
    have m := (a.law.ranges x p).first z t
    have n := (a.law.ranges y q).first z u
    rcases times a p t with ⟨s,h,i⟩|⟨s,h,i,_⟩ <;>
      rcases times a q u with ⟨d,j,k⟩|⟨d,j,k,_⟩ <;>
      omega

end Ternary.NardShift
