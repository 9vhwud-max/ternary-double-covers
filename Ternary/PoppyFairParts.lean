import Ternary.PoppyFairZero

/-! Evaluate the moment of one marked list in each block. -/
namespace Ternary.PoppyFair
open Cycle Lift
set_option maxHeartbeats 22750000
set_option maxRecDepth 22756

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
open PoppyFork
open PoppyHalf
open PoppyTurn
open PoppyRule
theorem two_blocks (h : Fair X (R++B)) (s : S.Sublist R) (g : G.Sublist B) (u : Rat) :
    tot X (fun x => chi S x*chi G x*wt u (R++B) x)=
      (X.length : Rat)*u^G.length*u^S.length := by
  have t := law h (s.append g) u
  have e : moment u X (R++B) (S++G)=
      tot X (fun x => chi S x*chi G x*wt u (R++B) x) :=
    SorrelSum.same (fun x _ => by rw [concat])
  rw [e,List.length_append,pAdd] at t
  rw [t]
  grind

end Ternary.PoppyFair
