import Ternary.NemesiaPaymentMonotone

/-! An all-zero reading leaves at most three quarters of the states usable. -/
namespace Ternary.NemesiaPayment
open Cycle Lift
set_option maxHeartbeats 20670000
set_option maxRecDepth 20676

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

theorem usable (h : Model k X Y D (q::Q)) (hz : z∈X) (e : arity q z=0) :
    4*Y.length≤3*X.length := by
  have b := forbidden h hz e
  have c := (NemesiaPair.census X q).1
  have r := (NemesiaPair.census Y q).1
  have s0 := clear h.good (by decide : 0 ≠ 1) (by decide)
  have s3 := clear h.good (by decide : 3 ≠ 1) (by decide)
  have s1 := bin_le h.sub q 1
  have s2 := bin_le h.sub q 2
  omega

end Ternary.NemesiaPayment
