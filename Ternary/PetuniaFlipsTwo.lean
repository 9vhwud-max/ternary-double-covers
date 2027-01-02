import Ternary.PetuniaEdgeWitness

/-! Flip opposite inner bits and retain the equal region. -/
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
theorem off (u : Left a b q) (v : r∈agreeSet R a.arm b.arm) : q≠r := by
  intro j
  subst r
  have f := (agree_mem v).2
  rw [present.mpr u.1,absent.mpr u.2] at f
  cases f

theorem off' (u : Left b a q) (v : r∈agreeSet R a.arm b.arm) : q≠r := by
  intro j
  subst r
  have f := (agree_mem v).2
  rw [present.mpr u.1,absent.mpr u.2] at f
  cases f

theorem two_on (t : ∀ s∈R++B, s x=(test q s == test r s))
    (u : Left a b q) (v : Left b a r) (m : s∈agreeSet R a.arm b.arm) :
    s x=true := by
  rw [t s (List.mem_append_left _ (agree_mem m).1)]
  simp [test,off u m,off' v m]

end Ternary.PetuniaFlips
