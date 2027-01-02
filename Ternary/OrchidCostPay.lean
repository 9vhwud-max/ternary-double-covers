import Ternary.OrchidCostLower

/-! No charge is needed when the pair is long. -/
namespace Ternary.OrchidCost
open Cycle Lift
set_option maxHeartbeats 21720000
set_option maxRecDepth 21726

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
theorem save (h : Short C X Y) (g : Short C U V) (b : Allow C Y V n)
    (u : 2*n<2^C.length) : 4*2^C.length≤3*(X.length+U.length) := by
  have w := OrchidTest.twice h
  have a := OrchidTest.twice g
  by_cases v : X.length<2^C.length
  · by_cases t : U.length<2^C.length
    · have j := need h g b
      have k := need g h (symmetric b)
      omega
    omega
  omega

end Ternary.OrchidCost
