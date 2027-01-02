import Ternary.OrchidMoneyAdd

/-! A third exact section bounds the shared supply. -/
namespace Ternary.OrchidMoney
open Cycle Lift
set_option maxHeartbeats 21740000
set_option maxRecDepth 21746

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
open OrchidWitness
open OrchidTest
open OrchidCost
open OrchidLines
theorem bind (h : Limited Y p q s)
    (v : Block 2 C X (Y.filter s)) :
    Allow C (Y.filter p) (Y.filter q) (debtL Y p q s) := by
  intro t a
  exact Nat.le_trans (charge h t) (Nat.add_le_add_right (roof v a) _)

end Ternary.OrchidMoney
