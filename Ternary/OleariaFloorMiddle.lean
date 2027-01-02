import Ternary.OleariaCoverTwice

/-! Even a first-position trigger leaves half the binary size. -/
namespace Ternary.OleariaFloor
open Cycle Lift
set_option maxHeartbeats 21650000
set_option maxRecDepth 21656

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
theorem middle (h : Block 2 C X Y) (e : Y.length≤2^C.length) :
    2^C.length+3*layer 0 1 Y (special C)≤2*X.length := by
  have a := OleariaEmpty.first_delay (P:=special C) (Nat.pow_pos (by decide)) e
  simpa only [Nat.one_mul] using delay h a

end Ternary.OleariaFloor
