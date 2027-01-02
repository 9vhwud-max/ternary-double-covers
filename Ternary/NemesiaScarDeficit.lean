import Ternary.NemesiaPaymentCost

/-! If the full reading is absent there is no room for singletons. -/
namespace Ternary.NemesiaScar
open Cycle Lift
set_option maxHeartbeats 20680000
set_option maxRecDepth 20686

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

theorem no_singleton (h : Model k X Y D (q::Q)) (hz : z∈X)
    (e : arity q z=0) (w : bin q X 3=0) : bin q Y 1=0 := by
  have a := forbidden h hz e
  have b := marginals h
  have c := NemesiaPair.census X q
  have s := bin_le h.sub q 1
  omega

end Ternary.NemesiaScar
