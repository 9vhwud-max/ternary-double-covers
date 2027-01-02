import Ternary.PoppyMixEnter

/-! Read the two resulting terms at the original row. -/
namespace Ternary.PoppyBill
open Cycle Lift
set_option maxHeartbeats 22800000
set_option maxRecDepth 22806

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
open PoppySign
open PoppyProduct
open PoppySample
open PoppyPart
open PoppyFork
open PoppyHalf
open PoppyTurn
open PoppyRule
open PoppyFair
open PoppyDrop
open PoppyIndex
open PoppyCharacter
open PoppyMix
theorem change_term (u : Rat) (h : Model X p R B (a::D))
    (s : S.Sublist R) (g : G.Sublist B) (t : x∈X) :
    term u R B (a::D) S G x=term u R B D S G x-
      u*term u R B D (delta R S a.arm) (delta B G a.leg) x := by
  unfold term
  rw [enter]
  have e := masks h s g t
  generalize chi S x*chi G x=l at e ⊢
  generalize chi (delta R S a.arm) x*chi (delta B G a.leg) x=m at e ⊢
  generalize sgn (a.out x)=r at e ⊢
  generalize wt u (strip R B D) x=z
  clear h s g t
  grind

end Ternary.PoppyBill
