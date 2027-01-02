import Ternary.NemesiaExchangeFilters

/-! Reordering the columns preserves any terminal count test. -/
namespace Ternary.NemesiaExchange
open Cycle Lift
set_option maxHeartbeats 20460000
set_option maxRecDepth 20466

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport

theorem perm_columns (e : Q.Perm R) (h : level P Q X) : level P R X := by
  induction e generalizing X with
  | nil => exact h
  | cons q _ ih =>
    rw [level]
    exact fun t => ih (section_at h t)
  | swap q r _ =>
    rw [level]
    intro t
    rw [level]
    intro u
    rw [commute]
    exact section_at (section_at h u) t
  | trans _ _ ih ig => exact ig (ih h)

end Ternary.NemesiaExchange
