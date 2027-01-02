import Ternary.ProteaExpandTail

/-! A mark avoiding all arms still avoids the suffix after toggling. -/
namespace Ternary.ProteaAlone
open Cycle Lift
set_option maxHeartbeats 22960000
set_option maxRecDepth 22966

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
def Avoids (S : List (α → Bool)) (D : List (Entry α)) :=
  ∀ d∈D, Apart S d.arm

theorem avoid_change (h : Pieces R (a::D)) (t : Avoids S (a::D)) :
    Avoids (delta R S a.arm) D := by
  intro d e q v j
  have f : q∉S := fun w => t d (List.mem_cons_of_mem _ e) q w j
  have z : q∉a.arm := fun w => ProteaExpand.disjoint h e q w j
  exact (PetuniaEdge.delta_mem v).2 ((absent.mpr f).trans (absent.mpr z).symm)

end Ternary.ProteaAlone
