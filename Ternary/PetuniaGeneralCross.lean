import Ternary.PetuniaStarOriented

/-! A crossing pair pays at least half the pivot length. -/
namespace Ternary.PetuniaGeneral
open Cycle Lift
set_option maxHeartbeats 22660000
set_option maxRecDepth 22666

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
open PetuniaMain
open PetuniaFree
open PetuniaCut
open PetuniaStar
theorem cross_width (g : Compatible R a b) (t : Cross a b) :
    R.length+1≤2*(width a+width b) := by
  obtain ⟨i,j⟩ := cross_fee g t
  omega

theorem triangle_width (h : Model X p R B (a::b::c::D)) (t : Triangle a b c) :
    3*(R.length+1)≤4*(width a+width b+width c) := by
  obtain ⟨i,j⟩ := List.pairwise_cons.mp (PetuniaMain.joint h)
  have e := cross_width (i b List.mem_cons_self) t.1
  have f := cross_width (i c (List.mem_cons_of_mem _ List.mem_cons_self)) t.2.1
  have z := cross_width ((List.pairwise_cons.mp j).1 c List.mem_cons_self) t.2.2.1
  omega

end Ternary.PetuniaGeneral
