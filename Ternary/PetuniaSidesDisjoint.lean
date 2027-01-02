import Ternary.PetuniaSidesCounting

/-! Disjoint masks contribute the sum of the two lengths. -/
namespace Ternary.PetuniaSides
open Cycle Lift
set_option maxHeartbeats 22600000
set_option maxRecDepth 22606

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
open PetuniaGlobal
open PetuniaRecord
open PetuniaAngle
open PetuniaSign
open PetuniaCycle
open PetuniaBound
open PetuniaEdge
open PetuniaFlips
open PetuniaShared
theorem disjoint_delta (n : P.Nodup) (u : Q.Sublist P) (v : S.Sublist P)
    (h : Apart Q S) : (delta P Q S).length=Q.length+S.length := by
  have f : ∀ q∈P, has Q q=true → has S q=false :=
    fun q _ w => absent.mpr (h q (present.mp w))
  rw [delta,bits _ _ _ f,submask n u,submask n v]

theorem leg_count (h : Model X p R B (a::b::D)) :
    (delta B a.leg b.leg).length=a.leg.length+b.leg.length :=
  disjoint_delta (parts h).2.1 (h.2 _ List.mem_cons_self).2.1
    (h.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1 (relist_near h)

end Ternary.PetuniaSides
