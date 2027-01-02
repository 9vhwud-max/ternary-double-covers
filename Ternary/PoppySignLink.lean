import Ternary.PoppySignBit

/-! Concatenation and symmetric difference multiply signs. -/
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
theorem concat (P Q : List (α → Bool)) (x : α) :
    chi (P++Q) x=chi P x*chi Q x := by
  rw [chi,code_append,times];rfl

theorem xor_mul (n : P.Nodup) (a : Q.Sublist P) (b : S.Sublist P) (x : α) :
    chi (delta P Q S) x=chi Q x*chi S x := by
  rw [chi,delta_code n a b,times];rfl

end Ternary.PoppySign
