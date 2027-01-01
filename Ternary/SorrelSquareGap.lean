import Ternary.SorrelSquareTransport

/-! The entire difference is a single triple functional. -/
namespace Ternary.SorrelSquare
open Cycle Lift
set_option maxHeartbeats 14320000
set_option maxRecDepth 14326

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
open SorrelGram (two)
def gap (I : List α) (w : Code ι α) (L : List ι) (b : Rat) (v : Bitset) :=
  P I w L b v-D I w L b v

theorem exactGap (I : List α) (w : Code ι α) (d : L.Nodup) (b s : Rat) :
    evalQ I.length (gap I w L b) s=tri L (whole I w b s) := by
  rw [←kernelSum]
  unfold gap evalQ
  apply SorrelSum.same
  intro v _
  dsimp only
  rw [SorrelGram.split I w d]
  grind

theorem difference (I : List α) (w : Code ι α) (d : L.Nodup) (b s : Rat) :
    evalQ I.length (P I w L b) s-evalQ I.length (D I w L b) s =
      tri L (whole I w b s) := by
  rw [←SorrelCorner.minus]
  exact exactGap I w d b s

end Ternary.SorrelSquare
