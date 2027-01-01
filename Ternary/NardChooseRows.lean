import Ternary.NardBandFactor

/-! The actual success count on one row. -/
namespace Ternary.NardChoose
open Cycle Lift
set_option maxHeartbeats 13530000
set_option maxRecDepth 13536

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
theorem row (a : Layer D T S g F e l) (x : P.Key) :
    sumAt (fun y => val ((select S T).live (x,y))) P.keys=
      P.keys.length*val (T.live x)+score T*val (!S x) := by
  cases h : S x
  · have q : T.live x=false := by
      cases t : T.live x
      · rfl
      have r := a.active x t
      simp [h] at r
    simp only [select,choose,h,q,Bool.not_false,↓reduceIte,show val false=0 from rfl,
      show val true=1 from rfl,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
    rfl
  simp only [select,choose,h,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    show val false=0 from rfl,Nat.mul_zero,Nat.add_zero]
  exact (GroveReady.constant (k:=val (T.live x)) (fun _ _ => rfl)).trans (Nat.mul_comm _ _)

theorem sum (f g : α → Nat) (V : List α) :
    sumAt (fun x => f x+g x) V=sumAt f V+sumAt g V := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    rw [GroveReady.cons,GroveReady.cons,GroveReady.cons,ih]
    omega

end Ternary.NardChoose
