import Ternary.OrchidMoneyBind

/-! A line of three exact sections needs only missed incidences. -/
namespace Ternary.OrchidMass
open Cycle Lift
set_option maxHeartbeats 21750000
set_option maxRecDepth 21756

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
open OrchidMoney
theorem line (h : Limited Y p q s)
    (g : Short C (X.filter p) (Y.filter p))
    (v : Short C (X.filter q) (Y.filter q))
    (e : Block 2 C (X.filter s) (Y.filter s)) :
    4*2^C.length ≤ 3*(occ X p+occ X q)+2*debtL Y p q s :=
  lower g v (bind h e)

end Ternary.OrchidMass
