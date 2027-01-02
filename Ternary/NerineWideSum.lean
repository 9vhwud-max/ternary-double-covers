import Ternary.NerineTwoOpposite

/-! The two ordinary restrictions exhaust every selected column bill. -/
namespace Ternary.NerineWide
open Cycle Lift
set_option maxHeartbeats 21140000
set_option maxRecDepth 21146

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
theorem sum (h : Links (c::C) X Y) (P : List (α → Bool)) :
    bill (Y.filter (c 0)) P + bill (Y.filter (c 1)) P = bill Y P := by
  unfold bill
  rw [other h,←Nat.mul_add,divide]

end Ternary.NerineWide
