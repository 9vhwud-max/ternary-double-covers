import Ternary.OleariaCoverAbsent

/-! The whole first class then has twice the binary size. -/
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
theorem twice (h : Block 2 C X Y) (e : Y.length=0) :
    X.length=2*2^C.length := by
  have a := area h
  rw [absent e,Nat.zero_add,Nat.mul_left_comm 2] at a
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) a

end Ternary.OleariaCover
