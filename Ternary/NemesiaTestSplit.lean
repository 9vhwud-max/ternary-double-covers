import Ternary.NemesiaShiftInvariant

/-! A Boolean test and its complement partition all parameters. -/
namespace Ternary.NemesiaTest
open Cycle Lift
set_option maxHeartbeats 20540000
set_option maxRecDepth 20546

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

theorem split_count (X : List α) (f : α → Bool) :
    (X.filter f).length+(X.filter (fun z => !f z)).length=X.length := by
  induction X with
  | nil => rfl
  | cons a X ih => cases e : f a <;> simp [e] <;> omega

end Ternary.NemesiaTest
