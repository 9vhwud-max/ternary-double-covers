import Ternary.OleariaTraceBreak

/-! Add all positive moments of the two ordinary second lists. -/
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
theorem join (h : Links (c::C) X Y) (P : List (α → Bool)) :
    total Y P=total (Y.filter (c 0)) P+total (Y.filter (c 1)) P := by
  unfold OleariaLocal.total
  rw [←OleariaCube.add]
  exact agree (fun S _ => (NerineWide.sum h S).symm)

end Ternary.OleariaTrace
