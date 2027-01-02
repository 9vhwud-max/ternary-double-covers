import Ternary.NemesiaPairWork

/-! The singleton filter has odd size above each fixed tail word. -/
namespace Ternary.NemesiaParity
open Cycle Lift
set_option maxHeartbeats 20610000
set_option maxRecDepth 20616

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

theorem odd_count (h : Proper (q::Q) X)
    (e : ∀ t, (X.filter (q t)).length%2=1) :
    bin q X 1%2=1 := by
  have m := (counted h).2
  unfold incidences at m
  have a := e 0
  have b := e 1
  have c := e 2
  omega

end Ternary.NemesiaParity
