import Ternary.PetuniaCenterChoice

/-! A non-free slim list has a centre or a crossing pair. -/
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
theorem star (h : Slim D) :
    Fan D ∨ ∃ a b E, D.Perm (a::b::E) ∧ Near a b E ∧ Cross a b := by
  by_cases t : Free D
  · exact Or.inl (Or.inl t)
  obtain ⟨a,b,E,v,w⟩ := extract t
  have z : Near a b E := ⟨reorder h v,w⟩
  rcases choice z v with g | g
  · exact Or.inl g
  exact Or.inr ⟨a,b,E,v,z,g⟩

end Ternary.PetuniaCenter
