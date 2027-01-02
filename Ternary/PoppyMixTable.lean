import Ternary.PoppyCharacterMasks

/-! The product without the pivot. -/
namespace Ternary.PoppyMix
open Cycle Lift
set_option maxHeartbeats 22790000
set_option maxRecDepth 22796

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
def strip (R B : List (α → Bool)) (D : List (Entry α)) :=
  (R++B)++D.map Entry.out

def term (u : Rat) (R B : List (α → Bool)) (D : List (Entry α))
    (S G : List (α → Bool)) (x : α) :=
  chi S x*chi G x*wt u (strip R B D) x

def coupled (u : Rat) (X : List α) (R B : List (α → Bool)) (D : List (Entry α))
    (S G : List (α → Bool)) := tot X (term u R B D S G)

theorem base (h : Fair X (R++B)) (s : S.Sublist R) (g : G.Sublist B) (u : Rat) :
    coupled u X R B [] S G=(X.length : Rat)*u^G.length*u^S.length := by
  unfold coupled term strip
  rw [List.map_nil,List.append_nil]
  exact two_blocks h s g u

end Ternary.PoppyMix
