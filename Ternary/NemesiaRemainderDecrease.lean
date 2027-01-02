import Ternary.NemesiaForceAlternatives

/-! The size allowance halves exactly on each trit. -/
namespace Ternary.NemesiaRemainder
open Cycle Lift
set_option maxHeartbeats 20710000
set_option maxRecDepth 20716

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

theorem smaller (h : Model 2 X Y D (q::Q))
    (e : X.length≤2*2^((q::Q).length)) (t : Fin 3) :
    (X.filter (q t)).length ≤ 2*2^Q.length := by
  have b := halve h t
  rw [List.length_cons,Nat.pow_succ] at e
  omega

end Ternary.NemesiaRemainder
