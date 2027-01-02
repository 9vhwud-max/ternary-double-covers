import Ternary.PetuniaSignDifference

/-! Read the pair of residual outputs as a single parity. -/
namespace Ternary.PetuniaSign
open Cycle Lift
set_option maxHeartbeats 22540000
set_option maxRecDepth 22546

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
theorem read_one (h : Model X p R B D) (w : d∈D) (u : x∈X) :
    d.out x=(!(code d.arm x == code d.leg x)) := by
  rw [(h.2 _ w).2.2 _ u,negative h w,code_append]
  cases code d.arm x <;> cases code d.leg x <;> rfl

theorem read_pair (h : Model X p R B (a::b::D)) (u : x∈X) :
    (a.out x == b.out x)=(code (delta R a.arm b.arm) x == code (delta B a.leg b.leg) x) := by
  have v : a∈a::b::D := List.mem_cons_self
  have w : b∈a::b::D := List.mem_cons_of_mem _ List.mem_cons_self
  rw [read_one h v u,read_one h w u,
    delta_code (parts h).1 (h.2 a v).1 (h.2 b w).1,
    delta_code (parts h).2.1 (h.2 a v).2.1 (h.2 b w).2.1]
  cases code a.arm x <;> cases code a.leg x <;> cases code b.arm x <;>
    cases code b.leg x <;> rfl

end Ternary.PetuniaSign
