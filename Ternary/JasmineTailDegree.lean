import Ternary.JasmineEscapeWindow

/-! Endpoint counts are bounded by the number of singletons. -/
namespace Ternary.JasmineTail
open Cycle Lift
set_option maxHeartbeats 18970000
set_option maxRecDepth 18976

open Lower Chart FuchsiaSpread FuchsiaRule
open GentianZone GentianWeights
open GentianHead (degree)
open GentianVariance (singles)
open JasmineCoin JasminePower JasmineBase
variable {n r l j k D : Nat} {v : Bool} {B C : Box n} {x : Window n}
open JasmineCensus
open JasmineWalk
open JasmineChance
open JasmineTilt
open JasmineEscape
open GentianLedger GentianLift GentianMeeting
variable {H : Nat} {A : List (Box n)}
theorem ceiling (v : Bool) (B : Box n) (x : Window n) : degree v B x≤singles B := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [degree,singles]
    apply Nat.add_le_add _ (ih _ _)
    unfold GentianEdge.sid
    split <;> omega

end Ternary.JasmineTail
