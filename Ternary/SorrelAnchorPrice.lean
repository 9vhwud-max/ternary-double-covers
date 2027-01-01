import Ternary.SorrelAnchorDecompose

/-! One processed axis or a common restriction. -/
namespace Ternary.SorrelAnchor
open Cycle Lift
set_option maxHeartbeats 14230000
set_option maxRecDepth 14236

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
theorem step (hb : 1≤b) (hp : 0≤p) (k : b^2*p≤b)
    (u : Cost L (applyAxis edgeSign w i F) c)
    (s : ∀ t, Cost (L.filter (avoid w i t)) F a) :
    Cost L (applyAxis (localQ b (1+2*p)) w i F)
      (b^2*p*c+half*(3*((b^2-b^2*p)*a))) := by
  have v := SorrelTests.scale u (Bound.nonneg (Rat.mul_nonneg (square b) hp))
  have r (t : Letter) := SorrelCube.active hb k (s t)
  have f := SorrelTests.add (SorrelTests.add (r 0) (r 1)) (r 2)
  rw [show ∀ x : Rat, x+x+x=3*x by intro x; grind] at f
  rw [factor]
  exact SorrelTests.add v (SorrelTests.scale f (Bound.nonneg SorrelPanel.positive))

end Ternary.SorrelAnchor
