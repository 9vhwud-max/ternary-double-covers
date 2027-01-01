import Ternary.SorrelDimensionCorrection

/-! A rational block length for halving the normalized mass. -/
namespace Ternary.SorrelOpener
open Cycle Lift
set_option maxHeartbeats 14910000
set_option maxRecDepth 14916

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}
open SorrelBand (Symbol Fee Plan apply4 Positive integrate)
variable {W : Plan n} {p : Fee} {a b c : Rat}
open SorrelScale (cash rate product)
open SorrelTotal (fee load)
open SorrelConstant (total shrink)
open SorrelAccumulate (localWeight plan bridge)
open SorrelUnion (singletons vol)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelPanel (half halves)
def band := 43200000000
def stages (k : Nat) := k/band
def shrinkage := bridge half

theorem unit : 0<shrinkage ∧ shrinkage≤1 := by decide +kernel

theorem double : 2≤shrinkage⁻¹^band := by
  have v : 1≤shrinkage⁻¹ := by decide +kernel
  exact Rat.le_trans (by decide +kernel) (SorrelBounds.lower v band)

theorem halve : shrinkage^band≤half := by
  have t := invDown (show (0:Rat)<2 by decide) double
  rw [invP,Rat.inv_inv,show (2:Rat)⁻¹=half by decide +kernel] at t
  exact t

end Ternary.SorrelOpener
