import Ternary.ProteaAwayUnmarked

/-! Containment of each later arm is preserved by the toggle. -/
namespace Ternary.ProteaSum
open Cycle Lift
set_option maxHeartbeats 22980000
set_option maxRecDepth 22986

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
def Holds (S : List (α → Bool)) (D : List (Entry α)) :=
  ∀ d∈D, d.arm⊆S

theorem suffix (t : Holds S (a::D)) : Holds S D :=
  fun d w => t d (List.mem_cons_of_mem _ w)

theorem hold_change (h : Pieces R (a::D)) (t : Holds S (a::D)) :
    Holds (delta R S a.arm) D := by
  intro d w q v
  have z : q∉a.arm := fun e => ProteaExpand.disjoint h w q e v
  have y : q∈S := suffix t _ w v
  apply List.mem_filter.mpr
  refine ⟨(h.2.1 d (List.mem_cons_of_mem _ w)).subset v,?_⟩
  unfold xorMask
  rw [present.mpr y,absent.mpr z]
  rfl

end Ternary.ProteaSum
