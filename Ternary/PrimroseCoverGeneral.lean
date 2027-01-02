import Ternary.PrimroseBlockWitness

/-! Apply the exponential estimate to actual boxes. -/
namespace Ternary.PrimroseCover
open Cycle Lift
set_option maxHeartbeats 23420000
set_option maxRecDepth 23426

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
theorem general (h : Double (U++V)) (e : Synced U V)
    (l : V.length=2^d → Delayed (2^d) 1 k V (readout d)) :
    2^k*(2*2^d) ≤ 2^k*(U++V).length+2^d := by
  rw [List.length_append]
  have a := full (OleariaScope.actual h e) (k:=k)
  unfold columns at a
  rw [NerineTransfer.table_size] at a
  exact a l

end Ternary.PrimroseCover
