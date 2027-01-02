import Ternary.ProteaInsidePowers

/-! A mark containing all arms gives the second product. -/
namespace Ternary.ProteaDifference
open Cycle Lift
set_option maxHeartbeats 23000000
set_option maxRecDepth 23006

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
open PetuniaThin PetuniaPair PetuniaContext PetuniaPairing PetuniaResidue
open PetuniaApart PetuniaCenter PetuniaLock PetuniaTriple PetuniaAlternatives
open PetuniaMirror PetuniaFree PetuniaCut PetuniaStar PetuniaGeneral
open PoppySign PoppyProduct PoppyDrop PoppyIndex PoppyNext PoppyPivot
open PoppyValue PoppySplit PoppyShift PoppyTwist PoppyBlank
open SorrelOrder (mulLe addLe powerLe oneP)
variable {j l t₀ : Nat}
open ProteaPowers
open ProteaCharges
open ProteaProduct
open ProteaExpand
open ProteaAlone
open ProteaAway
open ProteaSum
open ProteaInside
theorem inside (h : Pieces R D) (s : S.Sublist R) (t : Holds S D) (u : Rat) :
    value u R D S=u^(S.length-extent D)*late u D := by
  induction D generalizing S with
  | nil =>
    rw [value,late,SorrelProduct.nil,Rat.mul_one]
    rfl
  | cons a D ih =>
    have f := ProteaExpand.tail h
    have v := hold_change h t
    rw [recur,ih f s (suffix t),ih f (selected _ _ _) v,ProteaCharges.right,
      ProteaCharges.length]
    exact common (shrink h s t) (size f (selected _ _ _) v) _ _ _

end Ternary.ProteaDifference
