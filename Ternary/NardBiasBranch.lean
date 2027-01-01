import Ternary.NardBiasBudget

/-! Binary composition and weakening of numerical bounds. -/
namespace Ternary.NardBias
open Cycle Lift
set_option maxHeartbeats 13560000
set_option maxRecDepth 13566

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
open NardGuess (either select two)
open NardCopy (head ticks)
open NardPair (number complement)
open NardTop (quota slip)
theorem forked (u : Stock k F e l 1 2 c r m) :
    Stock (2*k) (1+F) (1+e) (1+l) 7 8 c (2*r) (2*m) := by
  obtain ⟨P,D,T,S,g,v,i,t,p⟩ := u
  exact ⟨_,_,_,_,_,NardCopy.parent v,NardTurn.headQuota i D,NardTop.branch v t,
    by rw [MyrrhCrown.width]; omega⟩

theorem loosen (u : Stock k F e l a b c r m) (q : l≤L)
    (t : M≤e) (v : m≤n) :
    Stock k F M L a b c r n := by
  obtain ⟨P,D,T,S,g,y,i,h,p⟩ := u
  refine ⟨P,D,T,S,g,⟨y.law,y.active,?_⟩,i,h,Nat.le_trans p v⟩
  intro x hx z u
  rcases y.range x hx z u with ⟨i,j⟩|⟨i,j,d⟩
  · exact Or.inl ⟨i,by omega⟩
  exact Or.inr ⟨i,by omega,d⟩

end Ternary.NardBias
