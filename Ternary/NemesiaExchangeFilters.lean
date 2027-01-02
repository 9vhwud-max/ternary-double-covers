import Ternary.NemesiaSupportSection

/-! Two successive tests commute. -/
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

theorem commute (X : List α) (p f : α → Bool) :
    (X.filter p).filter f=(X.filter f).filter p := by
  rw [List.filter_filter,List.filter_filter]
  exact List.filter_congr (fun _ _ => Bool.and_comm _ _)

end Ternary.NemesiaExchange
