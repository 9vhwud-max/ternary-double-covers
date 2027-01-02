import Ternary.HyacinthLedgerOptimal

/-! Filter raw occurrences by an arbitrary symmetric loopless relation. -/
namespace Ternary.HyacinthRow
open Cycle Lift
set_option maxHeartbeats 18350000
set_option maxRecDepth 18356

open Lower Chart
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
variable {α : Type} {L U : List α} {G : α → α → Bool} {b c : α}
variable {m q : Nat}
def Simple (G : α → α → Bool) : Prop :=
  (∀ b, G b b=false) ∧ ∀ b c, G b c=true → G c b=true

def deg (G : α → α → Bool) (L : List α) (b : α) := (L.filter (G b)).length

def active (G : α → α → Bool) (L : List α) (b : α) := decide (0<deg G L b)

def vertices (G : α → α → Bool) (L : List α) := L.filter (active G L)

theorem bounded (G : α → α → Bool) (L : List α) (b : α) :
    deg G L b≤L.length :=
  List.length_filter_le _ _

end Ternary.HyacinthRow
