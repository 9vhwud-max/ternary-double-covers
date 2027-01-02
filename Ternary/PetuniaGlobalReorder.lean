import Ternary.PetuniaAlternativesActual

/-! A residual permutation preserves the exact capped model. -/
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
theorem relist (h : Model X p R B D) (e : D.Perm E) :
    Model X p R B E := by
  refine ⟨⟨permute (((e.map Entry.out).append_left _).cons _) h.1.safe,
    h.1.fair,h.1.pivot⟩,?_⟩
  exact fun d w => h.2 d (e.mem_iff.mpr w)

theorem relist_near (h : Model X p R B (a::b::D)) :
    Apart a.leg b.leg := (List.pairwise_cons.mp (disjoint (all_legs h))).1 _
      List.mem_cons_self

end Ternary.PetuniaGlobal
