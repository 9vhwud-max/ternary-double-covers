import Ternary.PetuniaBoundSelections

/-! Both charge the same delay when supported. -/
namespace Ternary.PetuniaBound
open Cycle Lift
set_option maxHeartbeats 22560000
set_option maxRecDepth 22566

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
theorem direct_bound (h : Model X p R B (a::b::D))
    (g : x∈keep X (direct R B a b)) :
    R.length+1≤(delta R a.arm b.arm).length+(delta B a.leg b.leg).length+2 := by
  have t := supported (direct_safe h) (by simp [direct]) (fun _ w => direct_code h w) g
  simpa only [direct,List.length_append,List.length_cons,List.length_nil] using t

theorem reverse_bound (h : Model X p R B (a::b::D))
    (g : x∈keep X (reverse p R B a b)) :
    R.length+1≤(agreeSet R a.arm b.arm).length+(delta B a.leg b.leg).length+2+1 := by
  have t := supported (reverse_safe h) (by simp [reverse]) (fun _ w => reverse_code h w) g
  simpa only [reverse,List.length_append,List.length_cons,List.length_nil] using t

end Ternary.PetuniaBound
