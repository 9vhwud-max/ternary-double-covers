import Ternary.OrchidLinesStep

/-! Keep every occurrence in the common test estimate. -/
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
theorem charge (h : Limited Y p q s) (t : α → Bool) :
    ((Y.filter p).filter t).length+((Y.filter q).filter t).length ≤
    ((Y.filter s).filter t).length + debtL Y p q s := by
  induction Y with
  | nil => exact Nat.le_refl 0
  | cons x Y ih =>
    have a := local_price _ _ _ (t x) (h x List.mem_cons_self)
    specialize ih (fun y u => h y (List.mem_cons_of_mem _ u))
    unfold debtL miss at *
    rw [step_test,step_test,step_test,step_occ,step_occ]
    omega

end Ternary.OrchidMoney
