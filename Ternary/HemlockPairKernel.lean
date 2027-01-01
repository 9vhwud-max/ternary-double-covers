import Ternary.HemlockReadTest

/-! The masked annihilator as a shortened code. -/
namespace Ternary.HemlockPair
open Cycle Lift
set_option maxHeartbeats 12900000
set_option maxRecDepth 12906

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
def silent (U V : Set n → Prop) (A : List (Pt n)) (F : Set n) :=
  U F ∧ ∀ G, V G → dot A F G=false

theorem linear (u : Linear U) (V : Set n → Prop) (A : List (Pt n)) :
    Linear (silent U V A) := by
  rintro F G ⟨f,h⟩ ⟨g,k⟩
  refine ⟨u f g,?_⟩
  intro H v
  rw [HemlockRead.add,h _ v,k _ v]; rfl

theorem test (p : Free V A) :
    onSet (silent U V A) X = onSet U (off X (scope A)) := by
  funext F
  apply propext
  rw [HemlockMeasure.masked]
  constructor
  · rintro ⟨⟨s,h⟩,a⟩
    exact ⟨⟨s,a⟩,HemlockRead.free p h⟩
  rintro ⟨⟨s,a⟩,h⟩
  exact ⟨⟨s,fun G _ => HemlockRead.null h G⟩,a⟩

end Ternary.HemlockPair
