import Ternary.SorrelJointCharge

/-! Simultaneous complete sections with a common underlying point. -/
namespace Ternary.SorrelJoint
open Cycle Lift
set_option maxHeartbeats 15090000
set_option maxRecDepth 15096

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
theorem sections (h : Double A) (L : List ι) (x : ι → Face n) (j : ι → Nat)
    (u : tot L (fun i => excess (x i) (j i))<leak) :
    ∃ y, ∀ i∈L, ∀ z, ∀ b∈A, hit b (covers (x i) y z)=1 → j i<singles b := by
  let f (y : Point n) (i : ι) := 2^(j i)*visits A (x i) y
  have k : leak*avg (n:=n) (fun y => tot L (f y))≤
      tot L (fun i => excess (x i) (j i)) := by
    rw [SorrelProfile.swap,←SorrelSum.scale]
    exact SorrelSum.mono (fun i _ => test h (x i) (j i))
  have v : avg (n:=n) (fun y => tot L (f y))<1 := by
    apply (Rat.mul_lt_mul_left SorrelStep.positive).mp
    rw [Rat.mul_one]
    grind
  obtain ⟨y,t⟩ := SorrelCore.choose v
  refine ⟨y,?_⟩
  intro i a
  apply SorrelRangeEnd.force A _ _
  have p (e : ι) : 0≤f y e :=
    Rat.mul_nonneg (Rat.pow_nonneg (by decide)) (SorrelSum.nonneg
      (fun _ _ => Rat.mul_nonneg (Rat.pow_nonneg SorrelPanel.positive) Rat.natCast_nonneg))
  have b := SorrelCore.entry a p
  change f y i<1
  grind

end Ternary.SorrelJoint
