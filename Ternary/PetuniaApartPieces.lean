import Ternary.PetuniaApartNest

/-! All noncentral arms are disjoint in the nested case. -/
namespace Ternary.PetuniaApart
open Cycle Lift
set_option maxHeartbeats 22450000
set_option maxRecDepth 22456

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
def Center (a : Entry α) (D : List (Entry α)) :=
  Free D ∧ ∀ d∈D, d.arm⊆a.arm

theorem pieces (h : Near a b D) (t : ¬Wing b a) : Center a (b::D) := by
  obtain ⟨s,w⟩ := nest h t
  constructor
  · exact .cons (fun d u q v z => (w d u q z).2 v) (residue h)
  intro d u
  rcases List.mem_cons.mp u with rfl | v
  · exact s
  exact fun q z => (w d v q z).1

end Ternary.PetuniaApart
