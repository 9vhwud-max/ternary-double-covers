import Ternary.PetuniaFreeDisjoint

/-! Two long arms cannot coexist in a disjoint family. -/
namespace Ternary.PetuniaFree
open Cycle Lift
set_option maxHeartbeats 22630000
set_option maxRecDepth 22636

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
def Paid (a : Entry α) := a.arm.length≤width a

theorem heavy (n : R.Nodup) (l : a.arm.Sublist R) (r : b.arm.Sublist R)
    (c : Compatible R a b) (u : Apart a.arm b.arm) : Paid a ∨ Paid b := by
  by_cases z : a.arm=[]
  · exact Or.inl (by simp [Paid,z])
  by_cases w : b.arm=[]
  · exact Or.inr (by simp [Paid,w])
  have t := disjoint_fee n l r c u z w
  unfold Paid
  omega

end Ternary.PetuniaFree
