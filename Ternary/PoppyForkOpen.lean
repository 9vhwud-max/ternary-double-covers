import Ternary.PoppyForkRaw

/-! A signed moment with the leading factor unmarked. -/
namespace Ternary.PoppyFork
open Cycle Lift
set_option maxHeartbeats 22710000
set_option maxRecDepth 22716

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaGlobal PetuniaAngle PetuniaSign PetuniaSides PetuniaMain
open SorrelSum (tot)
open SorrelProduct (prodQ)
open SorrelOrder (pAdd)
variable {z₀ z₁ z₂ u v w : Rat} {C : List (α → Bool)}
open PoppySign
open PoppyProduct
open PoppySample
open PoppyPart
theorem skipped (u : Rat) (X : List α) (p : α → Bool) (P S : List (α → Bool)) :
    moment u X (p::P) S=(1+u)*moment u (X.filter p) P S+
      (1-u)*moment u (X.filter (fun x => !p x)) P S := by
  let g := fun b => 1+u*sgn b
  let f := fun x => chi S x*wt u P x
  have e : moment u X (p::P) S=tot X (fun x => g (p x)*f x) := by
    apply SorrelSum.same
    intro x _
    unfold f g
    rw [PoppyProduct.step]
    grind
  rw [e,pull]
  change (1+u*1)*moment u (X.filter p) P S+
    (1+u*(-1))*moment u (X.filter (fun x => !p x)) P S=_
  grind

end Ternary.PoppyFork
