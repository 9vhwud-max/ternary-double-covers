import Ternary.SorrelIdentityControl

/-! Explicit normalized price with a binary coupling. -/
namespace Ternary.SorrelIdentity
open Cycle Lift
set_option maxHeartbeats 14340000
set_option maxRecDepth 14346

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
theorem rational (b p : Rat) :
    flux b p=b^2*(3*half)*(1+((121:Rat)/500)*(2*p)) := by
  have r : rate-3*half=3*half*((121:Rat)/500)*2 := by decide +kernel
  unfold flux
  rw [r]
  grind

theorem transfer (hb : 1≤b) (hp : 0≤p) (k : b*p≤1) (h : Sep I w L) (d : L.Nodup) :
    Bound (evalQ I.length (gap I w L b) (1+2*p))
      (9*(b^2*(3*half)*(1+((121:Rat)/500)*(2*p)))^I.length) := by
  rw [←rational]
  exact off hb hp k h d

end Ternary.SorrelIdentity
