import Ternary.SorrelFactorZero

/-! Equality of the two polynomial totals. -/
namespace Ternary.SorrelFactor
open Cycle Lift
set_option maxHeartbeats 14330000
set_option maxRecDepth 14336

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
open SorrelSquare (gap)
theorem total (h : Sep I w L) (d : L.Nodup) (b : Rat) :
    tot (sets I.length) (gap I w L b)=0 := by
  have u := value h d b
  simpa only [evalQ,oneP,Rat.one_mul] using u

theorem equal (h : Sep I w L) (d : L.Nodup) (b : Rat) :
    evalQ I.length (P I w L b) 1=evalQ I.length (D I w L b) 1 := by
  have u := SorrelSquare.difference I w d b 1
  rw [vanish h] at u
  grind

end Ternary.SorrelFactor
