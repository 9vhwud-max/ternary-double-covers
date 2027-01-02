import Ternary.OrchidTestSymmetric

/-! A two-section estimate retaining the actual charge. -/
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
theorem lower (h : Short C X Y) (g : Short C U V) (b : Allow C Y V n) :
    4*2^C.length≤3*(X.length+U.length)+2*n := by
  have w := OrchidTest.twice h
  have a := OrchidTest.twice g
  by_cases u : 3*X.length<2*2^C.length
  · by_cases v : U.length<2^C.length
    · have t := need h g b u v
      omega
    omega
  by_cases t : 3*U.length<2*2^C.length
  · by_cases v : X.length<2^C.length
    · have q := need g h (symmetric b) t v
      omega
    omega
  omega

end Ternary.OrchidCost
