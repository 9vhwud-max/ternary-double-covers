import Ternary.PoppyRuleBase

/-! Evaluate every marked moment on a fair test list. -/
namespace Ternary.PoppyRule
open Cycle Lift
set_option maxHeartbeats 22740000
set_option maxRecDepth 22746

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
theorem law (h : Fair X P) (t : S.Sublist P) (u : Rat) :
    moment u X P S=X.length*u^S.length := by
  change Correct u X P S
  induction t generalizing X with
  | slnil => exact base _ _
  | cons _ _ ih => exact PoppyTurn.skip h (fun _ w => ih w)
  | cons_cons _ _ ih => exact mark h (fun _ w => ih w)

end Ternary.PoppyRule
