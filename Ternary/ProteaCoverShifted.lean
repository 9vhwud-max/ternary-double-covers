import Ternary.ProteaCoverUnshifted

/-! A containing mark leaves a complement avoiding every arm. -/
namespace Ternary.ProteaCover
open Cycle Lift
set_option maxHeartbeats 23010000
set_option maxRecDepth 23016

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
open ProteaDifference
theorem missed (t : Holds S D) : Avoids (missing R S) D := by
  intro d w q v e
  have z := (List.mem_filter.mp v).2
  rw [present.mpr (t d w e)] at z
  cases z

theorem shifted (h : Pieces R D) (s : S.Sublist R) (t : Holds S D) (u : Rat) :
    shift u R D S=u^(S.length-extent D)*late u D+
      u^(R.length+1-S.length)*early u D := by
  have z := PoppyValue.length h.1 s
  have e : R.length+1-S.length=(missing R S).length+1 := by omega
  rw [shift,inside h s t,ProteaAway.outside h (PoppyValue.subset _ _) (missed t),
    e,Rat.pow_succ]
  grind

end Ternary.ProteaCover
