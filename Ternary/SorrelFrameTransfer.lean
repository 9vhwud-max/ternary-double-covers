import Ternary.SorrelThinInduction

/-! A binary expansion without the separate tilt penalty. -/
namespace Ternary.SorrelFrame
open Cycle Lift
set_option maxHeartbeats 14260000
set_option maxRecDepth 14266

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
open SorrelThin (flux)
theorem admissible (h : 1≤b) (hp : b*p≤1) : b^2*p≤b := by
  have q := Rat.mul_le_mul_of_nonneg_left hp (show 0≤b by grind)
  grind

theorem transfer (hb : 1≤b) (hp : 0≤p) (k : b*p≤1) (h : Sep I w L) (d : L.Nodup) :
    Cost L (whole I w b (1+2*p)) (9*flux b p^I.length) := by
  have r := SorrelThin.bound (I:=[]) (J:=I) hb hp (admissible hb k) h d
  rw [SorrelRim.initial,List.length_nil,Rat.pow_zero,Rat.mul_one] at r
  exact r

end Ternary.SorrelFrame
