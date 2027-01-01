import Ternary.SorrelOriginWeight

/-! Preserving at least half the empty coefficient. -/
namespace Ternary.SorrelOrigin
open Cycle Lift
set_option maxHeartbeats 14430000
set_option maxRecDepth 14436

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
theorem keep (h : 8≤k^n) (p : 0<k) (s : 1≤m) (q : ∀ v, 0≤U v) :
    half*U (emptySet n) ≤ probe (sets n) (weight k n) U (96*m) := by
  let r := 96*m
  let z := weight k n
  let g (v : Bitset) := pass r r (z v)*U v
  have a (v : Bitset) : 0≤g v :=
    Rat.mul_nonneg (SorrelSeparate.even m (Rat.le_of_lt (positive p n v))) (q _)
  have u : half*U (emptySet n)≤g (emptySet n) :=
    Rat.mul_le_mul_of_nonneg_right (anchor h p (by unfold r; omega)) (q _)
  apply Rat.le_trans u
  apply Rat.le_trans (SorrelDoubleton.lower (SorrelCorner.has n) (a (emptySet n)))
  change _ ≤ tot (sets n) g
  apply SorrelSum.mono
  intro v _
  split
  · next t => rw [t]; exact Rat.le_refl
  exact a v

end Ternary.SorrelOrigin
