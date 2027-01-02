import Ternary.NemesiaExitClassify

/-! The threshold is strict for every such encoding, with repetitions allowed. -/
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

theorem strict (h : Model 2 X Y D Q) (b : X.length≤2*2^Q.length) :
    2^Q.length<Y.length := by
  have e := (dichotomy h b).2
  have a : 0<2^Q.length := Nat.pow_pos (by decide)
  omega

end Ternary.NemesiaExit
