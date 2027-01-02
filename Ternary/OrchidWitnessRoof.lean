import Ternary.OrchidWitnessHeavy

/-! Bound every test at an arbitrary third section. -/
namespace Ternary.OrchidWitness
open Cycle Lift
set_option maxHeartbeats 21700000
set_option maxRecDepth 21706

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
theorem roof (h : Block 2 C X Y) (r : p∈special C) :
    (Y.filter p).length ≤ 2^C.length := by
  have t := OleariaClasses.classes h.1 (List.singleton_sublist.mpr r)
  rw [next,zero] at t
  have a : 0<2^C.length := Nat.pow_pos (by decide)
  omega

end Ternary.OrchidWitness
