import Ternary.OleariaClassesJump

/-! Split the total positive moment at its first test. -/
namespace Ternary.OleariaTrace
open Cycle Lift
set_option maxHeartbeats 21600000
set_option maxRecDepth 21606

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
theorem split_total (Y : List α) (P : List (α → Bool)) (p : α → Bool) :
    total Y (p::P)=total Y P+2*total (Y.filter p) P := by
  unfold OleariaLocal.total
  have g : (fun S => bill Y (p::S)) = (fun S => 2*bill (Y.filter p) S) :=
    funext (NerineBudget.next Y p)
  rw [recurse,g,OleariaCube.pay]

end Ternary.OleariaTrace
