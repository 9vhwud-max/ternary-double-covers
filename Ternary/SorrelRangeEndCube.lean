import Ternary.SorrelRangeEndForce

/-! One section works for all completions. -/
namespace Ternary.SorrelRangeEnd
open Cycle Lift
set_option maxHeartbeats 15060000
set_option maxRecDepth 15066

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelUnion (size thin)
open SorrelBand (Plan Positive Fee Symbol)
open SorrelPanel (half halves)
open SorrelSupply (bulk bulkPos)
open SorrelScale (product rate)
open SorrelTotal (load fee)
open SorrelConstant (total shrink)
open SorrelOpener (shrinkage)
open SorrelRank (loose singles relabel covers seen)
open SorrelForce (extent)
open SorrelBranch (design row)
open SorrelMajority (visits)
theorem subcube (h : Double A) (x : Face n)
    (s : 2*2^j*bulk^loose x < leak*2^stages (count x)) :
    ∃ y, ∀ z, ∀ b∈A, hit b (covers x y z)=1 → j<singles b := by
  have p := Rat.mul_pos SorrelStep.positive
    (Rat.pow_pos (n:=stages (count x)) (by decide : (0:Rat)<2))
  have k := Rat.mul_le_mul_of_nonneg_left (SorrelLower.projected h x)
    (show (0:Rat)≤2^j from Rat.pow_nonneg (by decide))
  have a : avg (n:=n) (fun y => 2^j*visits A x y)<1 := by
    rw [SorrelProfile.scale]
    apply (Rat.mul_lt_mul_left p).mp
    grind
  obtain ⟨y,b⟩ := SorrelCore.choose a
  exact ⟨y,force A x y b⟩

end Ternary.SorrelRangeEnd
