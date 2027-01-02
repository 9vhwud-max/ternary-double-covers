import Ternary.NemesiaParityOdd

/-! Preserve odd coverage under the singleton filter. -/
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

theorem singleton_odd (h : Proper (q::Q) X) (e : Odd (q::Q) X) :
    Odd Q (X.filter (binAt q 1)) := by
  induction Q generalizing X with
  | nil => exact odd_count h (fun t => section_at e t)
  | cons r R ih =>
    rw [Odd,level]
    intro t
    rw [commute]
    have u := perm_good h (List.Perm.swap r q R)
    have v := perm_columns (List.Perm.swap r q R) e
    exact ih (tail_good u _) (section_at v t)

end Ternary.NemesiaParity
