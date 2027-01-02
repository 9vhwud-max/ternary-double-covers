import Ternary.ProteaAloneFactor

/-! A mark disjoint from every arm separates completely. -/
namespace Ternary.ProteaAway
open Cycle Lift
set_option maxHeartbeats 22970000
set_option maxRecDepth 22976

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
theorem outside (h : Pieces R D) (s : S.Sublist R) (t : Avoids S D) (u : Rat) :
    value u R D S=u^S.length*early u D := by
  induction D generalizing S with
  | nil => rw [value,early,SorrelProduct.nil,Rat.mul_one]
  | cons a D ih =>
    have x := ProteaExpand.tail h
    have y := disjoint_delta h.1 s (ProteaExpand.arm h) (t _ List.mem_cons_self)
    rw [recur,ih x s (fun d w => t d (List.mem_cons_of_mem _ w)),
      ih x (selected _ _ _) (avoid_change h t),y,ProteaCharges.left]
    exact factor_out _ _ _ _ _

end Ternary.ProteaAway
