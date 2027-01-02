import Ternary.GentianProjectPrefix

/-! Additive decomposition of both capped observables. -/
namespace Ternary.GentianProject
open Cycle Lift
set_option maxHeartbeats 17960000
set_option maxRecDepth 17966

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
theorem whole_split {β : Type} (H : Nat) (L : List α) (p : α → β)
    (f : α → Nat) (g : β → Nat) :
    whole H L (fun b => f b+g (p b))=whole H L f+whole H (L.map p) g := by
  unfold whole
  rw [List.length_map,total_split]
  split <;> rfl

theorem advance_split {β : Type} (H : Nat) (L : List α) (p : α → β)
    (f : α → Nat) (g : β → Nat) :
    advance H L (fun b => f b+g (p b))=advance H L f+advance H (L.map p) g := by
  unfold advance
  rw [total_split,List.map_take]

end Ternary.GentianProject
