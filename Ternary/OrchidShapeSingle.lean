import Ternary.OrchidEmptyArms

/-! Rotate a singleton to the chosen corner. -/
namespace Ternary.OrchidShape
open Cycle Lift
set_option maxHeartbeats 21910000
set_option maxRecDepth 21916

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
open OrchidMass
open OrchidScreen
open OrchidLift
open OrchidEntry
open OrchidFrame
open OrchidSupport
open OrchidExtent
open OrchidCentre
open OrchidVolume
open OrchidCount
open OrchidPairs
open OrchidCorners
open OrchidBorder
open OrchidSplit
open OrchidTwo
open OrchidEmpty
theorem single (h : Board C A B X Y [x]) : 4*2^C.length≤X.length := by
  obtain ⟨⟨i,a⟩,j,b⟩ := missing h List.mem_cons_self
  obtain ⟨k,m,q⟩ := order1 i
  obtain ⟨n,l,s⟩ := order1 j
  exact one_price (move h q s) a b

end Ternary.OrchidShape
