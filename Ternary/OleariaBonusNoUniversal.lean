import Ternary.OleariaBonusGeneral

/-! Excluding universal third-letter tests raises the synchronized bound. -/
namespace Ternary.OleariaBonus
open Cycle Lift
set_option maxHeartbeats 21670000
set_option maxRecDepth 21676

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
open OleariaMain
theorem no_universal (h : Double (U++V)) (e : Synced U V)
    (b : ∀ p∈readout d, ∃ x∈V, p x=false) :
    5*2^d≤3*(U++V).length := by
  rcases sizes h e with t | t | t
  · have w := twice (OleariaScope.actual h e) t
    rw [columns,NerineTransfer.table_size] at w
    rw [List.length_append]
    omega
  · have z := OleariaRate.two (Nat.pow_pos (by decide)) (Nat.le_of_eq t) b
    have a := general h e t z
    omega
  · rw [List.length_append]
    omega

end Ternary.OleariaBonus
