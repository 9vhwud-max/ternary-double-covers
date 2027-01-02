import Ternary.ProteaPairExpansion

/-! The third toggle returns a triangle to the empty mark. -/
namespace Ternary.ProteaThree
open Cycle Lift
set_option maxHeartbeats 23200000
set_option maxRecDepth 23206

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
theorem two_shift (n : R.Nodup) (h : Blank D) (v : a.arm.Sublist R)
    (l : c.arm.Sublist R) (t : Triangle a b c) (u : Rat) :
    u^width a*shift u R (b::c::D) a.arm=
      (single u R a-double u R a b-double u R a c+
        u^(width a+width b+width c)*(1+u^(R.length+1)))*reduction u D := by
  rw [PoppyShift.next,ProteaPaired.one n h v,
    ProteaPaired.one n h (selected _ _ _),triple_price n l t]
  unfold ProteaCompare.single double
  rw [pAdd u (width a+width b) (width c),pAdd u (width a) (width b),
    pAdd u (width a) (width c)]
  grind

end Ternary.ProteaThree
