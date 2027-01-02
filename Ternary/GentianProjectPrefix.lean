import Ternary.GentianShiftOwners

/-! Projecting a capped list preserves its length and order. -/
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
theorem kept_map {β : Type} (H : Nat) (L : List α) (p : α → β) :
    kept H (L.map p)=kept H L := by
  rw [kept_eq,kept_eq,List.length_map]

theorem total_split {β : Type} (L : List α) (p : α → β) (f : α → Nat) (g : β → Nat) :
    total L (fun b => f b+g (p b))=total L f+total (L.map p) g := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [total_cons,List.map_cons,ih,total_cons,total_cons]
    omega

end Ternary.GentianProject
