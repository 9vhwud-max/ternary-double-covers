import Ternary.JasmineChanceDeviation

/-! Sum the pointwise comparison with all mark indicators. -/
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
theorem sum_bound (h : 0<r) (u : r*k≤D) (v : Bool) (B : Box n) :
    2^k*((r+1)*r)^(singles B)*within B (breach D v B) ≤ within B (price r v B) := by
  rw [←times]
  unfold within
  apply census_mono
  intro x
  by_cases e : vol x B=1
  · exact Nat.mul_le_mul_left _ (local_bound h u e v)
  · have b : seen true x B=0 := by
      simp [marked,e]
    simp [b]

end Ternary.JasmineChance
