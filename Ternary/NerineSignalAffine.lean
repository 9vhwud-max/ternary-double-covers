import Ternary.NerineExactSizes

/-! Obtain a uniform affine law for the third letters of actual boxes. -/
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
def readout (d : Nat) := special (columns d)

theorem actual {U V : List (Box d)} (h : Double (U++V)) (v : Synced U V)
    (e : V.length=2^d) :
    Closed V (readout d) ∧ ∃ n≤d, ∀ y∈V,
      2^n*(cell V (readout d) y).length=2^d := by
  have t := affine (rail h v) (by rw [columns,table_size,e])
  unfold readout columns
  unfold columns at t
  rwa [table_size] at t

end Ternary.NerineSignal
