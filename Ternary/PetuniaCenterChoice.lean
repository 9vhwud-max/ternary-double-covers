import Ternary.PetuniaApartPieces

/-! Distinguish a central arm from crossing arms. -/
namespace Ternary.PetuniaCenter
open Cycle Lift
set_option maxHeartbeats 22460000
set_option maxRecDepth 22466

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
open PetuniaThin
open PetuniaPair
open PetuniaContext
open PetuniaBase
open PetuniaPairing
open PetuniaResidue
open PetuniaApart
def Fan (D : List (Entry α)) := Free D ∨ ∃ a E, D.Perm (a::E) ∧ Center a E

theorem choice (h : Near a b E) (v : D.Perm (a::b::E)) :
    Fan D ∨ Cross a b := by
  by_cases x : Wing a b
  · by_cases y : Wing b a
    · exact Or.inr ⟨h.2,x,y⟩
    exact Or.inl (Or.inr ⟨_,_,v,pieces h y⟩)
  exact Or.inl (Or.inr ⟨_,_,v.trans (.swap _ _ _),pieces (exchange h) x⟩)

end Ternary.PetuniaCenter
