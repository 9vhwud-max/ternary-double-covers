import Ternary.GentianChannelsAxis

/-! Identifying the common survivors on a line. -/
namespace Ternary.GentianChannels
open Cycle Lift
set_option maxHeartbeats 17910000
set_option maxRecDepth 17916

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
theorem commonHead (a : Fin 3) (v : Bool) (e : Side) :
    (if overlap (endAt (.one a) v) e=1 then 1-lost v (.one a) e else 0) =
    (if overlap (endAt (.one a) (!v)) e=1 then 1-lost (!v) (.one a) e else 0) := by
  cases e with
  | one b => revert a b v; decide
  | omitOne b => revert a b v; decide

theorem eq_true (B C : Box n) : span true B C=contrary B C := rfl

theorem eq_false (B C : Box n) : span false B C=loss C B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [span,events]
    change inLetter C.1 B.1 + span false B.2 C.2=_
    rw [ih]
    rfl

end Ternary.GentianChannels
