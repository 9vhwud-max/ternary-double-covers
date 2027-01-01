import Ternary.SorrelScatterCancellation

/-! At most two paying boxes at every image. -/
namespace Ternary.SorrelTriple
open Cycle Lift
set_option maxHeartbeats 14080000
set_option maxRecDepth 14086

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

open SorrelTags (Allows)
variable {B : ι → Box m} {P : (α → Letter) → Point m} {R : List (Box m)}
def owners (L : List ι) (B : ι → Box m) (v : Point m) :=
  L.filter fun x => decide (hit (B x) v=1)

omit [DecidableEq ι] in
theorem paid (L : List ι) (B : ι → Box m) (v : Point m) :
    (owners L B v).length≤tally (L.map B) v := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x L ih =>
    change _ ≤ hit (B x) v+tally (L.map B) v
    by_cases h : hit (B x) v=1
    · rw [h,show owners (x::L) B v=x::owners L B v by simp [owners,h],List.length_cons]
      omega
    rw [show owners (x::L) B v=owners L B v by simp [owners,h]]
    omega

omit [DecidableEq ι] in
theorem depth (c : Double (L.map B++R)) (v : Point m) :
    (owners L B v).length≤2 := by
  have r := paid L B v
  have s := c v
  rw [count_join] at s
  omega

omit [DecidableEq ι] in
theorem few {J : List ι} (s : J.length≤2)
    (i : x∈J) (j : y∈J) (k : z∈J) (d : x≠y) : z=x ∨ z=y := by
  match J with
  | [] => cases i
  | [_] => simp at i j; grind
  | [_,_] => simp at i j k; grind
  | _::_::_::_ => simp at s

end Ternary.SorrelTriple
