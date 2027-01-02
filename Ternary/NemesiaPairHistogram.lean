import Ternary.NemesiaAverageRead

/-! Two exact moment equations recover the available pairs. -/
namespace Ternary.NemesiaPair
open Cycle Lift
set_option maxHeartbeats 20600000
set_option maxRecDepth 20606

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
open NemesiaAverage

theorem census (X : List α) (q : Col α) :
    X.length=bin q X 0+bin q X 1+bin q X 2+bin q X 3 ∧
    incidences q X+bin q X 0=X.length+bin q X 2+2*bin q X 3 := by
  induction X with
  | nil => simp [bin,incidences]
  | cons a X ih =>
    simp only [bin_cons,add_state,List.length_cons]
    have e := range_three q a
    have g : arity q a=0 ∨ arity q a=1 ∨ arity q a=2 ∨ arity q a=3 := by omega
    rcases g with h|h|h|h <;> simp [h] <;> omega

end Ternary.NemesiaPair
