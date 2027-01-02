import Ternary.NemesiaScarPair

/-! Equal constant profiles leave room for at most three eighths pairs. -/
namespace Ternary.NemesiaMatching
open Cycle Lift
set_option maxHeartbeats 20690000
set_option maxRecDepth 20696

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
open NemesiaPair
open NemesiaParity
open NemesiaProject
open NemesiaSplit
open NemesiaUniform
open NemesiaFace
open NemesiaColour
open NemesiaPayment
open NemesiaScar

theorem pair_cap (h : Model k X Y D (q::Q)) (hz : z∈X)
    (e : arity q z=0) (w : 0<bin q X 3) : 8*bin q X 2≤3*X.length := by
  obtain ⟨b,hb,u⟩ := List.length_filter_pos_iff.mp w
  have g := exchange h hz hb e (of_decide_eq_true u)
  have a := forbidden h hz e
  have c := (NemesiaPair.census X q).2
  have r := marginals h
  omega

end Ternary.NemesiaMatching
