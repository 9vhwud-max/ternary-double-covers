import Ternary.NardGuessDisjoint

/-! Decoding the first coarsely eligible copy. -/
namespace Ternary.NardGuess
open Cycle Lift
set_option maxHeartbeats 13480000
set_option maxRecDepth 13486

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
open NardShift (delay)
theorem law (a : Layer D T S g F e l) (b : l+l≤e) (c : e≤F) :
    Law (two D g l) (select S T) F where
  ranges := by
    intro x p
    unfold select at *
    rcases casesOf p with ⟨_,h,r⟩|⟨_,h,r⟩ <;> rw [r]
    · exact wRange D ((NardShift.recover a b c).ranges _ h) _
    exact eRange (delay D g l) (a.law.ranges _ h) _
  same := by
    rintro ⟨x,w⟩ ⟨y,v⟩ z p q m n eq t
    unfold select at *
    rcases casesOf p with ⟨_,h,r⟩|⟨j,h,r⟩ <;> rw [r] at m t <;>
      rcases casesOf q with ⟨_,d,f⟩|⟨i,d,f⟩ <;> rw [f] at n t
    · exact westEq (NardShift.recover a b c) D m n eq t
    · exact False.elim (mixed a b m n i eq)
    · exact False.elim (mixed a b n m j eq.symm)
    · exact eastEq (delay D g l) a.law m n eq t

end Ternary.NardGuess
