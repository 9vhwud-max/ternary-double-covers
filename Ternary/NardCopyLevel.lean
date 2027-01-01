import Ternary.NardCopyFlag

/-! One binary level respects a reserved interval. -/
namespace Ternary.NardCopy
open Cycle Lift
set_option maxHeartbeats 13500000
set_option maxRecDepth 13506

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
theorem parent (a : Layer D T S g F e l) :
    Layer (meter D k 1 1) (candidate a.law) (head P D.c S) (ticks P D.c g)
      (1+F) (1+e) (1+l) where
  law := MyrrhGuess.law a.law (by decide) (by decide)
  active := fun _ h => active a h
  range := by
    rintro ⟨t,x,y⟩ p z m
    obtain ⟨rfl,h,b⟩ := (MyrrhCode.readyI _ _ _ _).mp p
    rw [MyrrhCode.packet a.law p h b] at m
    rcases MyrrhCrown.moves (a.law.ranges x h).next (a.law.ranges y b).next m with
      rfl|⟨u,t,rfl⟩|⟨v,t,rfl⟩
    · have q := (MyrrhSignal.crown D k 1 1 x y).2.1
      exact Or.inl ⟨by simp [ticks]; omega,by dsimp only [meter] at q ⊢; omega⟩
    · have q := (MyrrhFlow.turnL (D:=D) (a.law.ranges x h).next t y 1 1).2.1
      rcases a.range x h u t with ⟨i,j⟩|⟨i,j,f⟩
      · exact Or.inl ⟨by simp [ticks,i]; omega,by dsimp only [meter] at q ⊢; omega⟩
      exact Or.inr ⟨by simp [ticks,i],by dsimp only [meter] at q ⊢; omega,by simp [head,f,a.active y b]⟩
    · have q := (MyrrhFlow.turnR (D:=D) (a.law.ranges y b).next t x 1 1).2.1
      rcases a.range y b v t with ⟨i,j⟩|⟨i,j,f⟩
      · exact Or.inl ⟨by simp [ticks,i]; omega,by dsimp only [meter] at q ⊢; omega⟩
      exact Or.inr ⟨by simp [ticks,i],by dsimp only [meter] at q ⊢; omega,by simp [head,f,a.active x h]⟩

end Ternary.NardCopy
