import Ternary.PetuniaGeneralFull
import Ternary.SorrelProductFactors

/-! Encode even parity by a rational sign. -/
namespace Ternary.PoppySign
open Cycle Lift
set_option maxHeartbeats 22670000
set_option maxRecDepth 22676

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
def sgn (b : Bool) : Rat := if b then 1 else -1
def chi (S : List (α → Bool)) (x : α) := sgn (code S x)

theorem times (i j : Bool) : sgn (i == j)=sgn i*sgn j := by
  cases i <;> cases j <;> simp [sgn] <;> grind

theorem start (x : α) : chi [] x=1 := rfl

theorem link (p : α → Bool) (P : List (α → Bool)) (x : α) :
    chi (p::P) x=sgn (p x)*chi P x := times _ _

end Ternary.PoppySign
