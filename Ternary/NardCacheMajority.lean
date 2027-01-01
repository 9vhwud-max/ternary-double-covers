import Ternary.NardSquareReach

/-! A strict majority of the keys for a chosen height. -/
namespace Ternary.NardCache
open Cycle Lift
set_option maxHeartbeats 13640000
set_option maxRecDepth 13646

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
open NardSaved (span)
open NardAccount (line)
theorem budget (s h : Nat) (u : h≤2^s) :
    2^(h+1)≤2^(2^(s+1)) := by
  apply Nat.pow_le_pow_right (by decide)
  have b := Nat.two_pow_pos s
  rw [Nat.pow_succ]
  omega

theorem live (h R : Nat) (p : 0<R) (b : 2^(h+1)≤2^(2^R)) :
    ∃ P : Floor, ∃ D : Dial P, ∃ T : Issue P (2^h),
      Law D T (h*(R+span R)) ∧ P.d+1≤span (h+R) ∧ P.keys.length<2*score T := by
  obtain ⟨P,D,T,a,q,t⟩ := NardSquare.cover _ _ h p b
  exact ⟨P,D,T,a,t,MyrrhTotals.majority q (MyrrhRead.mass P)⟩

end Ternary.NardCache
