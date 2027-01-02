import Ternary.OleariaMainSharp

/-! A quantitative surplus even with an arbitrary trigger delay. -/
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
theorem general (h : Double (U++V)) (e : Synced U V)
    (b : V.length=2^d) (l : Delayed (2^d) 1 k V (readout d)) :
    (2*k+1)*2^d+(k+2)*layer 0 1 V (readout d) ≤ (k+1)*(U++V).length := by
  have v : Delayed (2^(columns d).length) 1 k V (special (columns d)) := by
    unfold columns
    rw [NerineTransfer.table_size]
    exact l
  have t := delay (OleariaScope.actual h e) v
  unfold columns at t
  rw [NerineTransfer.table_size] at t
  rw [List.length_append,b,Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2 k,
    Nat.one_mul,Nat.succ_mul k (2^d)]
  unfold readout columns
  omega

end Ternary.OleariaBonus
