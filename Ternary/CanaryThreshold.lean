import Ternary.CanaryCombine
import Ternary.CanaryUniform
import Ternary.CanaryTower

/-! The nine-dimensional threshold. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
theorem impossible {L : List (Box 5)} (h : Thin L) : False := by
  by_cases v : Level L
  · exact no_uniform h v
  exact no_perfect h v

theorem five : StrictFive := by
  intro L h
  have := Skylark.top h
  have u := Skylark.weight_scale h
  unfold Skylark.low Skylark.weight at u
  apply Nat.le_of_not_lt; intro k
  exact impossible ⟨h,by omega⟩

theorem weight {L : List (Box 5)} (h : Double L) : 47≤L.length+C L 5 := by
  have := five L h
  have u := Skylark.weight_scale h
  unfold Skylark.low Skylark.weight at u
  omega

theorem price6 {L : List (Box 6)} (h : Double L) :
    731≤55*C L 0+41*C L 1+24*C L 2+12*C L 3+4*C L 4 := tilted five h

theorem remaining {L : List (Box 6)} (h : Double L) :
    rate L<182 ↔ C L 0=0 ∧ C L 1=7 ∧ C L 2=5 ∧ C L 3=16 ∧ C L 4=33 :=
  last_row five h

theorem eight : Depth 8 313 := gain8 five

theorem nine : Depth 9 806 := gain9 five

/-- The dimension-nine case of the proper-box conjecture. -/
theorem lower9 {L : List (Box 9)} (h : Double L) : 2^9≤L.length := reach9 five h

end Ternary.Canary
