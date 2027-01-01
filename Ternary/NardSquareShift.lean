import Ternary.NardAccountJoint

/-! A short initial block and the full-length step. -/
namespace Ternary.NardSquare
open Cycle Lift
set_option maxHeartbeats 13630000
set_option maxRecDepth 13636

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
theorem short (q : h≤R) (w : c≤2^(2^R)) : line R c h := by
  unfold line
  have g : span R≤span (h+R) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5 (by omega))
  by_cases i : h=0
  · subst h
    exact NardOracle.tighten (NardAccount.initial R c) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.two_pow_pos _)
  have a := NardAccount.addRow (NardAccount.initial R c)
    (Nat.pos_of_ne_zero i) q w
  rw [Nat.add_zero,Nat.mul_one] at a
  exact NardOracle.tighten a (Nat.le_refl _) (Nat.le_refl _) g

theorem longer (b : line R c h) (p : 0<R) (w : c≤2^(2^R)) :
    line R c (R+h) := by
  have a := NardAccount.addRow b p (Nat.le_refl R) w
  rw [NardAccount.space,←Nat.add_assoc] at a
  exact a

end Ternary.NardSquare
