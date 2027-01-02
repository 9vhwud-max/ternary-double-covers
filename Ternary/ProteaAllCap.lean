import Ternary.ProteaFinalBudget

/-! A cap on all selection bills bounds every rational tilt in the unit interval. -/
namespace Ternary.ProteaAll
open Cycle Lift
set_option maxHeartbeats 23280000
set_option maxRecDepth 23286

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
open ProteaCover
open ProteaFormula
open ProteaFree
open ProteaSplit
open ProteaCenter
open ProteaRise
open ProteaLimit
open ProteaOne
open ProteaLate
open ProteaShift
open ProteaOriented
open ProteaStar
open ProteaCross
open ProteaMean
open ProteaSquare
open ProteaCompare
open ProteaPaired
open ProteaTriangle
open ProteaPair
open ProteaThree
open ProteaBlank
open ProteaBand
open ProteaSimple
open ProteaBound
open ProteaCouple
open ProteaTriple
open ProteaFinal
theorem cap (w : Scale u) (h : ∀ S, S.Sublist P → (bill X S : Rat)≤v) :
    volume u X P≤v := by
  induction P generalizing X v with
  | nil =>
    have t := h [] (.refl _)
    rw [PoppyFair.fair_volume (NerineBalance.empty _) u]
    rwa [NerineBudget.zero] at t
  | cons p P ih =>
    rw [ProteaFinal.branch]
    apply budget w (ih (fun _ e => h _ (e.cons _)))
    have a : ∀ S, S.Sublist P → (bill (X.filter p) S : Rat)≤v/2 := by
      intro S e
      have g := h _ (e.cons_cons p)
      rw [NerineBudget.next,Rat.natCast_mul,Rat.natCast_ofNat] at g
      grind
    have t := ih a
    grind

end Ternary.ProteaAll
