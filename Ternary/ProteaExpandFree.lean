import Ternary.ProteaProductBlank

/-! A simple hypothesis retaining all arm inclusions. -/
namespace Ternary.ProteaExpand
open Cycle Lift
set_option maxHeartbeats 22950000
set_option maxRecDepth 22956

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
def Pieces (R : List (α → Bool)) (D : List (Entry α)) :=
  R.Nodup ∧ (∀ a∈D, a.arm.Sublist R) ∧ Free D

theorem pieces (h : Model X p R B D) (w : Free D) : Pieces R D :=
  ⟨(parts h).1,fun _ e => (h.2 _ e).1,w⟩

theorem arm (h : Pieces R (a::D)) : a.arm.Sublist R := h.2.1 _ List.mem_cons_self

end Ternary.ProteaExpand
