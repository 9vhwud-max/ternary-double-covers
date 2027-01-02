import Ternary.OrchidTestNeed

/-! Orient the test toward either short section. -/
namespace Ternary.OrchidTest
open Cycle Lift
set_option maxHeartbeats 21710000
set_option maxRecDepth 21716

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
theorem symmetric (h : Allow C Y V n) : Allow C V Y n := by
  intro p s
  rw [Nat.add_comm]
  exact h p s

theorem twice (g : Short C X Y) : 2^C.length≤2*X.length := by
  have w := OleariaFloor.middle g.1 (Nat.le_of_eq g.2)
  omega

end Ternary.OrchidTest
