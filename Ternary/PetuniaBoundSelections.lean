import Ternary.PetuniaCycleReverse

/-! Both parity relations are positional selections. -/
namespace Ternary.PetuniaBound
open Cycle Lift
set_option maxHeartbeats 22560000
set_option maxRecDepth 22566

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
theorem end_pair (a b : Entry α) (D : List (Entry α)) :
    [a.out,b.out].Sublist ((a::b::D).map Entry.out) :=
  ((List.nil_sublist _).cons_cons _).cons_cons _

theorem direct_safe (h : Model X p R B (a::b::D)) :
    Safe X (direct R B a b) (R.length+1) :=
  shorten h.1.safe (((List.filter_sublist.append List.filter_sublist).append
    (end_pair a b D)).cons _)

theorem reverse_safe (h : Model X p R B (a::b::D)) :
    Safe X (reverse p R B a b) (R.length+1) :=
  shorten h.1.safe (((List.filter_sublist.append List.filter_sublist).append
    (end_pair a b D)).cons_cons _)

end Ternary.PetuniaBound
