import Ternary.NerineSignalAffine

/-! Every subprojection has uniform occupied fibres in the intermediate case. -/
namespace Ternary.NerineSignal
open Cycle Lift
set_option maxHeartbeats 21230000
set_option maxRecDepth 21236

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
open NerineWide
open NerineJoin
open NerinePrice
open NerineTrace
open NerineExtent
open NerineConsequence NemesiaLabel
open NerineTransfer
open NerineEscort
open NerineExact
theorem all {U V : List (Box d)} (h : Double (U++V)) (v : Synced U V)
    (e : V.length=2^d) :
    EvenCells V (readout d) :=
  every (rail h v) (by rw [columns,table_size,e])

end Ternary.NerineSignal
