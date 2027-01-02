import Ternary.PetuniaMirrorNested

/-! Normalize the two circuit lengths in the same units. -/
namespace Ternary.PetuniaMain
open Cycle Lift
set_option maxHeartbeats 22620000
set_option maxRecDepth 22626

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
open PetuniaMirror
def width (a : Entry α) := a.leg.length+1

def Compatible (R : List (α → Bool)) (a b : Entry α) :=
  (Meet a b → R.length+1≤(delta R a.arm b.arm).length+width a+width b) ∧
  (Wing a b → Wing b a → (delta R a.arm b.arm).length≤width a+width b)

theorem two (h : Model X p R B (a::b::D)) : Compatible R a b := by
  obtain ⟨m,t⟩ := constraints h
  rw [leg_count h] at m t
  have z := PetuniaSides.partition R a.arm b.arm
  unfold Compatible width
  constructor
  · intro w
    specialize m w
    omega
  intro u v
  specialize t u v
  omega

end Ternary.PetuniaMain
