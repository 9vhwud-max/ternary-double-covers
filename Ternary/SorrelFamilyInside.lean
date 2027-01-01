import Ternary.SorrelFamilySection

/-! A common sampled-coordinate floor for every touching box. -/
namespace Ternary.SorrelFamily
open Cycle Lift
set_option maxHeartbeats 15080000
set_option maxRecDepth 15086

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
theorem inside (h : Double A) (x : Face n)
    (u : 24*loose x≤41*m) (p : j+loose x+m+2≤stages (count x)) :
    ∃ y, ∀ z, ∀ b∈A, hit b (covers x y z)=1 → j<singletons x b := by
  obtain ⟨y,k⟩ := cube h x u p
  have bound {d : Nat} (w : Face d) (b : Box d) :
      singles b≤singletons w b+loose w := by
    induction d with
    | zero => exact Nat.le_refl 0
    | succ d ih =>
      rw [singles,singletons,loose]
      have t := ih w.2 b.2
      have v : thin b.1≤1 := by cases b.1 <;> simp [thin]
      split <;> omega
  refine ⟨y,?_⟩
  intro z b l v
  have s := k z b l v
  have t := bound x b
  omega

end Ternary.SorrelFamily
