import Ternary.PetuniaSignDecode

/-! Combine two outputs with the two mask differences. -/
namespace Ternary.PetuniaCycle
open Cycle Lift
set_option maxHeartbeats 22550000
set_option maxRecDepth 22556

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
noncomputable def direct (R B : List (α → Bool)) (a b : Entry α) :=
  (delta R a.arm b.arm ++ delta B a.leg b.leg)++[a.out,b.out]

noncomputable def reverse (p : α → Bool) (R B : List (α → Bool)) (a b : Entry α) :=
  p::((agreeSet R a.arm b.arm ++ delta B a.leg b.leg)++[a.out,b.out])

theorem direct_code (h : Model X p R B (a::b::D)) (u : x∈X) :
    code (direct R B a b) x=true := by
  rw [direct,code_append,code_append,more,NerineParity.one,read_pair h u,beq_iff_eq]

end Ternary.PetuniaCycle
