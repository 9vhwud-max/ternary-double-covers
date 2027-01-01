import Ternary.NardCopyLevel

/-! The actual eligible keys are among the coarse ones. -/
namespace Ternary.NardPair
open Cycle Lift
set_option maxHeartbeats 13510000
set_option maxRecDepth 13516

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
def number (P : Floor) (S : P.Key → Bool) :=
  sumAt (fun x => val (S x)) P.keys

theorem complement (S : P.Key → Bool) :
    number P S+number P (fun x => !S x)=P.keys.length := by
  unfold number
  induction P.keys with
  | nil => rfl
  | cons x A ih =>
    rw [GroveReady.cons,GroveReady.cons,List.length_cons]
    simp only at ih ⊢
    have g : val (S x)+val (!S x)=1 := by cases S x <;> decide
    omega

theorem bounds (a : Layer D T S g F e l) :
    score T≤number P S ∧ number P S≤P.keys.length := by
  refine ⟨BraidBranch.mono ?_,by have := complement (P:=P) S; omega⟩
  intro x _
  change val (T.live x)≤val (S x)
  cases h : T.live x
  · exact Nat.zero_le _
  rw [a.active x h]
  exact Nat.le_refl _

end Ternary.NardPair
