import Ternary.NardOracleExact

/-! Finishing a block and weakening the global bounds. -/
namespace Ternary.NardOracle
open Cycle Lift
set_option maxHeartbeats 13600000
set_option maxRecDepth 13606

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
open NardBias (Stock)
open NardRow (ready)
theorem assemble (u : ready k H c r m) (t : 2^R*16^j≤e) (p : c≤2^(2^R)) :
    ready (2^j*k) (j+(H+e)) c (2^j*r+1) (2^R*(16^j*m)) := by
  obtain ⟨P,D,T,S,g,v,q,a,d⟩ := NardScore.block u t
  exact ⟨P,D,T,v.law,release v q a p,d⟩

theorem tighten (u : ready k H c r m) (f : H≤F) (v : r≤n) (t : m≤L) :
    ready k F c n L := by
  obtain ⟨P,D,T,q,a,b⟩ := u
  refine ⟨P,D,T,⟨?_,q.same⟩,?_,Nat.le_trans b t⟩
  · intro x p
    refine ⟨(q.ranges x p).next,?_,(q.ranges x p).address⟩
    intro z h
    have r := (q.ranges x p).first z h
    omega
  have i := Nat.mul_le_mul_right P.keys.length v
  omega

end Ternary.NardOracle
