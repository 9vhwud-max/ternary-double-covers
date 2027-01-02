import Ternary.PetuniaFlipsTwo

/-! The two chosen residual tests pass simultaneously. -/
namespace Ternary.PetuniaFlips
open Cycle Lift
set_option maxHeartbeats 22580000
set_option maxRecDepth 22586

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
theorem pass_two (h : Model X p R B D) (m : x∈X)
    (t : ∀ s∈R++B, s x=(test q s == test r s))
    (u : q∈R) (v : r∈R) (w : d∈D) (z : has d.arm q≠has d.arm r) :
    d.out x=true := by
  have i := (h.2 d w).2.1.subset
  have y : q∉d.leg := fun j => (parts h).2.2 q u (i j)
  have l : r∉d.leg := fun j => (parts h).2.2 r v (i j)
  rw [PeonyLock.double_bit h m t w,join,join,absent.mpr y,absent.mpr l,
    Bool.or_false,Bool.or_false]
  exact bne_iff_ne.mpr z

theorem legs_on (h : Model X p R B D)
    (t : ∀ s∈R++B, s x=(test q s == test r s))
    (u : q∈R) (v : r∈R) (w : s∈B) : s x=true := by
  have i : q≠s := fun j => (parts h).2.2 q u (j ▸ w)
  have z : r≠s := fun j => (parts h).2.2 r v (j ▸ w)
  rw [t s (List.mem_append_right _ w)]
  simp [test,i,z]

end Ternary.PetuniaFlips
