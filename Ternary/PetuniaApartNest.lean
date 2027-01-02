import Ternary.PetuniaResidueFree

/-! Without a second wing all remaining arms lie on one side. -/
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
theorem nest (h : Near a b D) (t : ¬Wing b a) :
    b.arm⊆a.arm ∧ ∀ d∈D, ∀ q∈d.arm, Left a b q := by
  constructor
  · intro q w
    exact Classical.byContradiction (fun z => t ⟨q,w,z⟩)
  intro d w q v
  rcases either h w v with e | e
  · exact e
  exact False.elim (t ⟨q,e⟩)

end Ternary.PetuniaApart
