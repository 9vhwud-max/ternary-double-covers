import Ternary.JasmineWalkExact

/-! The one-sided event and its local comparison. -/
namespace Ternary.JasmineChance
open Cycle Lift
set_option maxHeartbeats 18940000
set_option maxRecDepth 18946

open Lower Chart FuchsiaSpread FuchsiaRule
open GentianZone GentianWeights
open GentianHead (degree)
open GentianVariance (singles)
open JasmineCoin JasminePower JasmineBase
variable {n r l j k D : Nat} {v : Bool} {B C : Box n} {x : Window n}
open JasmineCensus
open JasmineWalk
def breach (D : Nat) (v : Bool) (B : Box n) (x : Window n) :=
  if degree (!v) B x+D≤degree v B x then 1 else 0

theorem local_bound (h : 0<r) (u : r*k≤D) (b : vol x B=1) (v : Bool) :
    (2^k*((r+1)*r)^(singles B))*breach D v B x≤price r v B x := by
  rw [breach,←JasmineCensus.tally b v]
  split
  · rw [Nat.mul_one]
    exact exchange h (by omega)
  · simp

end Ternary.JasmineChance
