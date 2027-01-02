import Ternary.OleariaVolumeCancel

/-! Count first rows according to the least possible doubling width. -/
namespace Ternary.OleariaVolume
open Cycle Lift
set_option maxHeartbeats 21630000
set_option maxRecDepth 21636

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
theorem delay (h : Block 2 C X Y)
    (l : Delayed (2^C.length) 1 k Y (special C)) :
    k*2^C.length+(k+2)*layer 0 1 Y (special C)≤(k+1)*X.length := by
  have v : 0<2^C.length := Nat.pow_pos (by decide)
  have a := OleariaBalance.simple v (jump h.1) l
  rw [NerineWide.length] at a
  exact cancel v (area h) a

end Ternary.OleariaVolume
