import Ternary.NemesiaSpanExact

/-! The sum of the three trit counts is the sum of the side sizes. -/
namespace Ternary.NemesiaAverage
open Cycle Lift
set_option maxHeartbeats 20590000
set_option maxRecDepth 20596

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope
open NemesiaResidue
open NemesiaDelete
open NemesiaProper
open NemesiaChange
variable {D : Move α}
open NemesiaLayer
open NemesiaShift
open NemesiaTest
open NemesiaRestrict
open NemesiaHalves
open NemesiaStage
open NemesiaSpan

def incidences (q : Col α) (X : List α) :=
  (X.filter (q 0)).length+(X.filter (q 1)).length+(X.filter (q 2)).length

theorem add_state (q : Col α) (z : α) (X : List α) :
    incidences q (z::X) = arity q z+incidences q X := by
  unfold arity incidences
  cases a : q 0 z <;> cases b : q 1 z <;> cases c : q 2 z <;>
    simp [a,b,c] <;> omega

theorem marginals (h : Model k X Y D (q::Q)) :
    2*incidences q X=3*X.length := by
  have a := halve h 0
  have b := halve h 1
  have c := halve h 2
  unfold incidences
  omega

end Ternary.NemesiaAverage
