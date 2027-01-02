import Ternary.GentianWeightsMass

/-! Ordered quotas and all-or-nothing losses. -/
namespace Ternary.GentianLedger
open Cycle Lift
set_option maxHeartbeats 17890000
set_option maxRecDepth 17896

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
def kept (H : Nat) (L : List α) := (L.take H).length

def whole (H : Nat) (L : List α) (g : α → Nat) :=
  if L.length≤H then total L g else 0

def advance (H : Nat) (L : List α) (g : α → Nat) :=
  total (L.take H) g

theorem kept_eq (H : Nat) (L : List α) : kept H L=min H L.length :=
  List.length_take

theorem room_left (H : Nat) (L : List α) : kept H L≤H := by
  rw [kept_eq]
  omega

end Ternary.GentianLedger
