import Ternary.PetuniaSharedWitness

/-! Simultaneous supports give two independent numerical tests. -/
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
theorem constraints (h : Model X p R B (a::b::D)) :
    (Meet a b → R.length+1≤(delta R a.arm b.arm).length+
      (delta B a.leg b.leg).length+2) ∧
    (Wing a b → Wing b a → R.length+1≤(agreeSet R a.arm b.arm).length+
      (delta B a.leg b.leg).length+2+1) := by
  constructor
  · intro w
    obtain ⟨x,g⟩ := PetuniaEdge.witness h w
    exact direct_bound h g
  intro u v
  obtain ⟨x,g⟩ := reverse_witness h u v
  exact reverse_bound h g

end Ternary.PetuniaShared
