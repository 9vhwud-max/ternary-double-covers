import Ternary.NemesiaMatchingSymmetric

/-! Bound the actual trit total when both constant readings occur. -/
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

theorem truncate (h : Model k X Y D (q::Q)) (hz : z∈X)
    (e : arity q z=0) (w : 0<bin q X 3) :
    8*incidences q Y≤8*Y.length+3*X.length := by
  rw [(counted h.good).1]
  have a := pair_cap h hz e w
  have b := bin_le h.sub q 2
  omega

end Ternary.NemesiaMatching
