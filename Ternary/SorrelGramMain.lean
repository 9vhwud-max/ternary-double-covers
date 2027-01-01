import Ternary.SorrelDiagonalEstimate

/-! Extracting the index diagonal in the positive square. -/
namespace Ternary.SorrelGram
open Cycle Lift
set_option maxHeartbeats 14310000
set_option maxRecDepth 14316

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
theorem sq (d : L.Nodup) (f : ι → Rat) :
    (tot L f)^2=tot L (fun x => f x^2)+tot (pairs L) (fun e => f e.1*f e.2) := by
  simp only [show ∀ a : Rat, a^2=a*a by intro a; grind]
  rw [SorrelExchange.times]
  exact SorrelExchange.diagonal d (fun e => f e.1*f e.2)

theorem main (I : List α) (w : Code ι α) (L : List ι) (b : Rat) (v : Bitset) :
    tot L (fun x => tot L (fun y => row I w b v x y^2))=D I w L b v := by
  unfold D
  rw [SorrelExchange.openPairs]
  apply SorrelSum.same
  intro x _
  apply SorrelSum.same
  intro y _
  simp only [row]
  split
  · exact (by decide +kernel : (0:Rat)^2=0)
  rfl

end Ternary.SorrelGram
