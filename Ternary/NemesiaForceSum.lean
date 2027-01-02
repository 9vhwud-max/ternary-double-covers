import Ternary.NemesiaMatchingTruncate

/-! Combine the inductive contributions of all three slices. -/
namespace Ternary.NemesiaForce
open Cycle Lift
set_option maxHeartbeats 20700000
set_option maxRecDepth 20706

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
open NemesiaMatching

theorem add_slices (h : Model k X Y D (q::Q))
    (e : ∀ t, 3*(X.filter (q t)).length≤4*(Y.filter (q t)).length) :
    9*X.length≤8*incidences q Y := by
  have b := marginals h
  have u := e 0
  have v := e 1
  have w := e 2
  unfold incidences at *
  omega

end Ternary.NemesiaForce
