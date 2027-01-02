import Ternary.OleariaVolumeDelay

/-! When the second class is empty all its positive bills vanish. -/
namespace Ternary.OleariaCover
open Cycle Lift
set_option maxHeartbeats 21640000
set_option maxRecDepth 21646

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
theorem absent (e : Y.length=0) (P : List (α → Bool)) :
    OleariaLocal.total Y P=0 := by
  rw [List.eq_nil_of_length_eq_zero e]
  have t : ∀ S : List (α → Bool), bill [] S=0 := by
    intro S
    induction S with
    | nil => exact zero _
    | cons p S ih => rw [next,List.filter_nil,ih,Nat.mul_zero]
  unfold OleariaLocal.total
  rw [show bill ([] : List α)=(fun _ => 0) from funext t,OleariaCube.constant,Nat.mul_zero]

end Ternary.OleariaCover
