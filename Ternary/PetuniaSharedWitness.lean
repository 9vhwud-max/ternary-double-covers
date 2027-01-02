import Ternary.PetuniaFlipsRead

/-! The complementary circuit is supported when both wings occur. -/
namespace Ternary.PetuniaShared
open Cycle Lift
set_option maxHeartbeats 22590000
set_option maxRecDepth 22596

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
theorem reverse_witness (h : Model X p R B (a::b::D)) (l : Wing a b) (k : Wing b a) :
    ∃ x, x∈keep X (reverse p R B a b) := by
  obtain ⟨q,u,u'⟩ := l
  obtain ⟨r,v,v'⟩ := k
  have i : a∈a::b::D := List.mem_cons_self
  have j : b∈a::b::D := List.mem_cons_of_mem _ List.mem_cons_self
  have y := (h.2 a i).1.subset u
  have z := (h.2 b j).1.subset v
  obtain ⟨x,m,t⟩ := realize h.1.fair h.1.safe.pos (fun s => test q s == test r s)
  refine ⟨x,NerineEvent.mem.mpr ⟨m,?_⟩⟩
  intro s w
  rcases List.mem_cons.mp w with rfl | g
  · exact PeonyLock.pivot_same h m t y z
  rcases List.mem_append.mp g with d | d
  · rcases List.mem_append.mp d with f | f
    · exact two_on t ⟨u,u'⟩ ⟨v,v'⟩ f
    exact legs_on h t y z (delta_mem f).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at d
  rcases d with rfl | rfl
  · apply pass_two h m t y z i
    rw [present.mpr u,absent.mpr v'];decide
  apply pass_two h m t y z j
  rw [present.mpr v,absent.mpr u'];decide

end Ternary.PetuniaShared
