import Ternary.SorrelThinCombination

/-! A uniform bound for every intermediate product. -/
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
theorem bound (hb : 1≤b) (hp : 0≤p) (k : b^2*p≤b)
    (h : Sep (I++J) w L) (d : L.Nodup) :
    Cost L (both I J w b (1+2*p)) (9*rate^I.length*flux b p^J.length) := by
  induction J generalizing L I with
  | nil =>
    rw [List.append_nil] at h
    rw [SorrelRim.terminal,List.length_nil,Rat.pow_zero,Rat.mul_one]
    exact SorrelWitness.freeCost h d
  | cons i J ih =>
    rw [List.length_cons]
    apply tariff hb hp k
    · have e := ih (SorrelTruncate.move h) d
      rw [List.length_cons] at e
      exact e
    intro t
    exact ih (SorrelTruncate.cut h t) (List.Nodup.sublist List.filter_sublist d)

end Ternary.SorrelThin
