import Ternary.NemesiaExchangeOrders

/-! Reordering parameters does not change a word count. -/
namespace Ternary.NemesiaScope
open Cycle Lift
set_option maxHeartbeats 20470000
set_option maxRecDepth 20476

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange

theorem perm_states (e : X.Perm Y) (h : level P Q X) : level P Q Y := by
  induction Q generalizing X Y with
  | nil => simp only [level,←e.length_eq] at *; exact h
  | cons q Q ih =>
    rw [level]
    exact fun t => ih (e.filter (q t)) (section_at h t)

end Ternary.NemesiaScope
