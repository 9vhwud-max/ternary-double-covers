import Ternary.SorrelDiagonalKernel

/-! A uniform estimate for all admissible radii. -/
namespace Ternary.SorrelDiagonal
open Cycle Lift
set_option maxHeartbeats 14300000
set_option maxRecDepth 14306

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

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelLift (twist side localQ)
open SorrelRim (whole)
open SorrelShape (mass)
open SorrelTravel (tri Pay)
open SorrelThin (flux)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelGenerator (score)
variable [DecidableEq ι]
open SorrelOutput (row P D)
theorem evaluate (I : List α) (w : Code ι α) (L : List ι) (b s : Rat) :
    evalQ I.length (D I w L b) s=mass I w L (diagRadius b s) := by
  unfold D
  rw [exchange I.length (pairs L) (fun (e : ι×ι) v => score I w b e.1 e.2 v^2) s]
  simp only [localId,mass]

theorem upper (h : Sep I w L) (d : L.Nodup) {s : Rat}
    (u : half≤diagRadius b s) :
    evalQ I.length (D I w L b) s≤L.length*(2*(diagRadius b s+half)^I.length) := by
  rw [evaluate]
  exact SorrelCap.long h d u

end Ternary.SorrelDiagonal
