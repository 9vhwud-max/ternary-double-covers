import Ternary.OrchidTwoDistinct

/-! Include coincident omissions in the two-rectangle bound. -/
namespace Ternary.OrchidTwo
open Cycle Lift
set_option maxHeartbeats 21890000
set_option maxRecDepth 21896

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
theorem two (h : Board C A B X Y [x,y]) :
    5*2^C.length≤2*X.length := by
  obtain ⟨⟨i,l⟩,j,u⟩ := missing h List.mem_cons_self
  obtain ⟨⟨a,r⟩,b,v⟩ := missing h (List.mem_cons_of_mem _ List.mem_cons_self)
  by_cases e : i=a
  · subst a
    have t := clear_row (i:=i) h (fun _ => by simp [atB,occ,siteB,l,r])
    omega
  by_cases f : j=b
  · subst b
    have t := clear_col (i:=j) h (fun _ => by simp [atB,occ,siteB,u,v])
    omega
  obtain ⟨m,q⟩ := order2 i a e
  obtain ⟨n,s⟩ := order2 j b f
  exact distinct (move h q s) l r u v

end Ternary.OrchidTwo
