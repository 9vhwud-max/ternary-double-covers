import Ternary.PetuniaMirrorBits

/-! Evaluate two nested arms exactly. -/
namespace Ternary.PetuniaMirror
open Cycle Lift
set_option maxHeartbeats 22610000
set_option maxRecDepth 22616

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
open PetuniaSides
theorem nested (n : P.Nodup) (u : Q.Sublist P) (v : S.Sublist P)
    (h : S⊆Q) : (delta P Q S).length+S.length=Q.length := by
  have f : ∀ q∈P, has S q=true → has Q q=true :=
    fun _ _ w => present.mpr (h (present.mp w))
  have z := contained P _ _ f
  rwa [submask n v,submask n u] at z

end Ternary.PetuniaMirror
