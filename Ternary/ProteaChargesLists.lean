import Ternary.ProteaPowersDecrease

/-! Two products on an oriented disjoint family. -/
namespace Ternary.ProteaCharges
open Cycle Lift
set_option maxHeartbeats 22930000
set_option maxRecDepth 22936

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
def extent (D : List (Entry α)) := total D (fun a => a.arm.length)

def early (u : Rat) (D : List (Entry α)) :=
  prodQ D (fun a => 1-u^(a.arm.length+width a))

def late (u : Rat) (D : List (Entry α)) :=
  prodQ D (fun a => u^a.arm.length-u^width a)

theorem length (a : Entry α) (D : List (Entry α)) :
    extent (a::D)=a.arm.length+extent D := total_cons _ _ _

end Ternary.ProteaCharges
