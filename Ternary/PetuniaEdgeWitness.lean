import Ternary.PetuniaEdgeMembership

/-! A single inner flip supports the direct relation. -/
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
theorem witness (h : Model X p R B (a::b::D)) (w : Meet a b) :
    ∃ x, x∈keep X (direct R B a b) := by
  obtain ⟨q,u,v⟩ := w
  have i : a∈a::b::D := List.mem_cons_self
  have j : b∈a::b::D := List.mem_cons_of_mem _ List.mem_cons_self
  have y := (h.2 a i).1.subset u
  obtain ⟨x,m,t⟩ := realize h.1.fair h.1.safe.pos (test q)
  refine ⟨x,NerineEvent.mem.mpr ⟨m,?_⟩⟩
  intro r l
  rcases List.mem_append.mp l with s | s
  · rcases List.mem_append.mp s with g | g
    · rw [t r (List.mem_append_left _ (delta_mem g).1)]
      simp [test,avoid_one g u v]
    have b' := (delta_mem g).1
    have z : q≠r := fun e => (parts h).2.2 q y (e ▸ b')
    rw [t r (List.mem_append_right _ b')]
    simp [test,z]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at s
  rcases s with rfl | rfl
  · exact (mask h m t i).trans (present.mpr (List.mem_append_left _ u))
  exact (mask h m t j).trans (present.mpr (List.mem_append_left _ v))

end Ternary.PetuniaEdge
