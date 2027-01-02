import Ternary.PetuniaGlobalReorder

/-! Transport a head-pair implication to every pair of positions. -/
namespace Ternary.PetuniaGlobal
open Cycle Lift
set_option maxHeartbeats 22510000
set_option maxRecDepth 22516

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
open PetuniaCenter
open PetuniaSwitch
open PetuniaLock
open PetuniaTriple
open PetuniaAlternatives
theorem pairwise {K : Entry α → Entry α → Prop}
    (h : ∀ a b E, D.Perm (a::b::E) → K a b) : D.Pairwise K := by
  induction D with
  | nil => exact .nil
  | cons d D ih =>
    refine .cons ?_ (ih ?_)
    · intro b w
      obtain ⟨E,e⟩ := gather w
      exact h _ _ E (e.cons d)
    intro a b E z
    exact h _ _ (d::E) ((z.cons d).trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons a (List.Perm.swap _ _ _))))

end Ternary.PetuniaGlobal
