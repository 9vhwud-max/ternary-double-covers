import Ternary.SorrelSignsStrict

/-! A single balanced pair for each fixed test. -/
namespace Ternary.SorrelSigns
open Cycle Lift
set_option maxHeartbeats 14120000
set_option maxRecDepth 14126

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)
open SorrelGradient (phase row sign2 sign3)
open SorrelPhase (atom dot)
variable [DecidableEq ι]
open SorrelWalsh (W off edge)

open SorrelPanel (half halves)
open SorrelShape (mass)
open SorrelUniform (mag sample)
open SorrelTilt (dist)
open SorrelAxis (base chip rate)
open SorrelTilt (total)
open SorrelHolder (freshSum)
open SorrelWeight (correction)
open SorrelAbsolute (rho gain matchRate)
open SorrelCancel (cost)
theorem balanced (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) (t : 4*rho^I.length≤L.length) :
    ∃ e∈pairs L, 8*mag (freshSum I L w f e) ≤ 3*((L.length : Rat)-2) := by
  have s := SorrelSieve.fractional h d p t
  unfold cost mass at s
  rw [←SorrelSum.scale,←SorrelSum.scale] at s
  apply Classical.byContradiction
  intro k
  apply Rat.not_le.mpr _ s
  apply strict (existsEdge I w d t)
  intro e he
  have r := Rat.not_le.mp (show ¬8*mag (freshSum I L w f e) ≤
      3*((L.length : Rat)-2) from fun b => k ⟨e,he,b⟩)
  have y := Rat.mul_lt_mul_of_pos_right r (positive I (w e.1) (w e.2))
  unfold dist
  grind

end Ternary.SorrelSigns
