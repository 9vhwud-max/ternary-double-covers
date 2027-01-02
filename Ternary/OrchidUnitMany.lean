import Ternary.OrchidUnitLess

/-! Positive tests in an exact section cost half a unit. -/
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
theorem many (h : Block 2 C X Y) (v : X.length<2^C.length)
    (u : Y.length=2^C.length) (r : p∈special C) :
    2^C.length≤2*(Y.filter p).length := by
  have e := OleariaClasses.classes h.1 (List.singleton_sublist.mpr r)
  rw [next,zero] at e
  have t := seen h (Nat.le_of_eq u) v r
  omega

end Ternary.OrchidUnit
