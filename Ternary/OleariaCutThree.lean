import Ternary.OleariaTraceJoin

/-! The three section bills contribute with weights one, one and two. -/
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
theorem three (h : Links (c::C) X Y) :
    total Y (special (c::C)) =
      total (Y.filter (c 0)) (special C) + total (Y.filter (c 1)) (special C) +
      2*total (Y.filter (c 2)) (special C) := by
  rw [NerineWide.cons,split_total,join h]

end Ternary.OleariaCut
