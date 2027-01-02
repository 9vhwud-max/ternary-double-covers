import Ternary.OleariaCutThree

/-! Combine the weighted bills and the partition of the first rows. -/
namespace Ternary.OleariaCut
open Cycle Lift
set_option maxHeartbeats 21610000
set_option maxRecDepth 21616

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail NerineTwo NerineWide NerineExact NerineSignal
open OleariaShare OleariaLocal OleariaFace OleariaTrigger
variable {U V : List (Box d)}
open OleariaScope
open OleariaSource
open OleariaClasses
open OleariaTrace
theorem cost {x y z a b m t s : Nat} (h : a+b=m)
    (e : x+t*a=s) (f : y+t*a=s) (g : z+t*b=s) :
    x+y+2*z+2*t*m=4*s := by
  rw [←h,Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc]
  omega

end Ternary.OleariaCut
