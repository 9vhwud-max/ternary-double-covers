import Ternary.NemesiaFaceCount

/-! Pay the unused parameters at an empty profile. -/
namespace Ternary.NemesiaColour
open Cycle Lift
set_option maxHeartbeats 20660000
set_option maxRecDepth 20666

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

theorem forbidden (h : Model k X Y D (q::Q)) (hz : z∈X) (u : arity q z=0) :
    X.length ≤ 4*(bin q X 0+bin q X 3) := by
  have e := flat_mass h.space h.aff hz ((edge_bits q z).2.2.mpr (Or.inl u))
  rwa [endpoint_count] at e

end Ternary.NemesiaColour
