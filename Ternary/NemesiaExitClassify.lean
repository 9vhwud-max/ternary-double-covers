import Ternary.NemesiaRemainderInduct

/-! The size bound on the ambient list gives only two possible lengths. -/
namespace Ternary.NemesiaExit
open Cycle Lift
set_option maxHeartbeats 20720000
set_option maxRecDepth 20726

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
open NemesiaForce
open NemesiaRemainder

theorem dichotomy (h : Model 2 X Y D Q) (b : X.length≤2*2^Q.length) :
    X.length=2*2^Q.length ∧
    (Y.length=2*2^Q.length ∨ 2*Y.length=3*2^Q.length) := by
  have q := floor_size h
  have r := classify h b
  omega

end Ternary.NemesiaExit
