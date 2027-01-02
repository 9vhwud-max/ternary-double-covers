import Ternary.PetuniaBoundSupport

/-! Read the two inner selections at a shared bit. -/
namespace Ternary.PetuniaEdge
open Cycle Lift
set_option maxHeartbeats 22570000
set_option maxRecDepth 22576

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
theorem delta_mem (g : q∈delta P Q S) :
    q∈P ∧ has Q q≠has S q := by
  obtain ⟨t,w⟩ := List.mem_filter.mp g
  exact ⟨t,bne_iff_ne.mp w⟩

theorem agree_mem (g : q∈agreeSet P Q S) :
    q∈P ∧ has Q q=has S q := by
  obtain ⟨t,w⟩ := List.mem_filter.mp g
  exact ⟨t,Classical.byContradiction (fun v => by
    have e : xorMask (has Q) (has S) q=true := bne_iff_ne.mpr v
    rw [e] at w;cases w)⟩

theorem avoid_one (g : r∈delta P Q S) (u : q∈Q) (v : q∈S) : q≠r := by
  intro e
  subst r
  exact (delta_mem g).2 ((present.mpr u).trans (present.mpr v).symm)

end Ternary.PetuniaEdge
