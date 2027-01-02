import Ternary.OleariaFloorFloor

/-! Prove the three-halves inequality directly on actual boxes. -/
namespace Ternary.OleariaMain
open Cycle Lift
set_option maxHeartbeats 21660000
set_option maxRecDepth 21666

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
open OleariaCut
open OleariaSum
open OleariaVolume
open OleariaCover
open OleariaFloor
theorem size (h : Double (U++V)) (e : Synced U V) :
    3*2^d≤2*(U++V).length := by
  have t := OleariaFloor.floor (OleariaScope.actual h e)
  rw [columns,NerineTransfer.table_size] at t
  rw [List.length_append]
  exact t

end Ternary.OleariaMain
