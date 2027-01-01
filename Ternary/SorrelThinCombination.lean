import Ternary.SorrelRimRecurrences

/-! Exact local scalar accounting. -/
namespace Ternary.SorrelThin
open Cycle Lift
set_option maxHeartbeats 14250000
set_option maxRecDepth 14256

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelTravel (Pay tri)
open SorrelTruncate (avoid allow)
open SorrelTests (Cost test)

open SorrelLift (twist side localQ mult unitPrice)
open SorrelContrast (same xi live pay plusFee minusFee)
open SorrelWitness (edgeSign free)
variable {F : Pay ι} {r : Rat}
open SorrelCube (block)
open SorrelAnchor (applyAxis)
open SorrelRim (whole both)
def flux (b p : Rat) := b^2*(3*half+(rate-3*half)*p)

theorem combine (b p a c : Rat) :
    b^2*p*(a*rate*c)+half*(3*((b^2-b^2*p)*(a*c)))=a*(c*flux b p) := by
  unfold flux
  grind

theorem tariff (h : 1≤b) (s : 0≤p) (k : b^2*p≤b)
    (u : Cost L (both (i::I) J w b (1+2*p)) (9*rate^(I.length+1)*flux b p^J.length))
    (v : ∀ t, Cost (L.filter (avoid w i t)) (both I J w b (1+2*p))
      (9*rate^I.length*flux b p^J.length)) :
    Cost L (both I (i::J) w b (1+2*p)) (9*rate^I.length*flux b p^(J.length+1)) := by
  rw [SorrelRim.advance,Rat.pow_succ,←Rat.mul_assoc 9] at u
  have e := SorrelAnchor.step h s k u v
  rw [combine,←Rat.pow_succ] at e
  rw [SorrelRim.peel]
  exact e

end Ternary.SorrelThin
