import Ternary.OrchidSilenceLayer

/-! A cheap first list forces every test to be seen. -/
namespace Ternary.OrchidUnit
open Cycle Lift
set_option maxHeartbeats 21690000
set_option maxRecDepth 21696

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
theorem seen (h : Block 2 C X Y) (u : Y.length≤2^C.length)
    (v : X.length<2^C.length)
    (r : p∈special C) : 0<(Y.filter p).length := by
  have m := OleariaFloor.middle h u
  by_cases t : (Y.filter p).length=0
  · have a := layer_bound r t
    rw [NerineWide.length] at a
    omega
  omega

end Ternary.OrchidUnit
