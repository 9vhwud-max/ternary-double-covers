import Ternary.GentianCombineCancel

/-! An unsigned form of the squared imbalance. -/
namespace Ternary.GentianEnergy
open Cycle Lift
set_option maxHeartbeats 18030000
set_option maxRecDepth 18036

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
open GentianMeeting
open GentianEdge
open GentianBudget
open GentianShift
open GentianProject
open GentianHead
open GentianSplit
open GentianTail
open GentianOrder
open GentianLift
open GentianCombine
def gap (p q : Nat) := (p-q)^2+(q-p)^2

theorem identity (p q : Nat) : gap p q+2*p*q=p^2+q^2 := by
  unfold gap
  rcases Nat.le_total p q with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.add_sub_cancel_left]
    grind
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (by omega)]
    grind

end Ternary.GentianEnergy
