import Ternary.PrimroseActualPair

/-! A full-length delay permits at most one missing box. -/
namespace Ternary.PrimroseLevel
open Cycle Lift
set_option maxHeartbeats 23450000
set_option maxRecDepth 23456

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
open PrimroseCancel
open PrimrosePartial
open PrimroseTotal
open PrimroseBlock
open PrimroseCover
open PrimroseGap
open PrimroseActual
theorem last (h : Double (U++V)) (e : Synced U V)
    (l : V.length=2^d → Delayed (2^d) 1 d V (readout d)) :
    2*2^d ≤ (U++V).length+1 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=d))
  rw [Nat.mul_add,Nat.mul_one]
  exact general h e l

end Ternary.PrimroseLevel
