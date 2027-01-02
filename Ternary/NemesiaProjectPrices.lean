import Ternary.NemesiaParityTail

/-! Pay all four one-column sections from the proper list. -/
namespace Ternary.NemesiaProject
open Cycle Lift
set_option maxHeartbeats 20620000
set_option maxRecDepth 20626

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

theorem four_prices {A : Nat} (h : Proper (q::Q) X)
    (e : ∀ t, A≤(X.filter (q t)).length) (s : A≤bin q X 1) :
    2*A≤X.length := by
  have w := (counted h).2
  unfold incidences at w
  have a := e 0
  have b := e 1
  have c := e 2
  omega

end Ternary.NemesiaProject
