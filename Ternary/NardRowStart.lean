import Ternary.NardChainMajority

/-! A fresh block ignores the tail when deciding eligibility. -/
namespace Ternary.NardRow
open Cycle Lift
set_option maxHeartbeats 13580000
set_option maxRecDepth 13586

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
def ready (k H c r m : Nat) :=
  ∃ P : Floor, ∃ D : Dial P, ∃ T : Issue P k,
    Law D T H ∧ c*P.keys.length≤c*score T+r*P.keys.length ∧ P.d+1≤m

theorem beginRow (u : ready k H c r m) (e : Nat) :
    Stock k (H+e) e 1 1 2 c r m := by
  obtain ⟨P,D,T,a,h,t⟩ := u
  obtain ⟨b,d⟩ := NardTop.start h
  have v : Stock k (H+e) e 0 1 2 c r m := ⟨_,_,_,_,_,NardCoarse.fresh a e,b,d,t⟩
  exact NardBias.loosen v (by decide) (Nat.le_refl _) (Nat.le_refl _)

end Ternary.NardRow
