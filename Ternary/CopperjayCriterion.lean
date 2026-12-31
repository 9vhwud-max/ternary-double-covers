import Ternary.CopperjayBalance

/-! Strictness from simultaneous component balance on missing-cell graphs. -/
namespace Ternary.Copperjay
open Cycle Lift
set_option maxHeartbeats 7360000
set_option maxRecDepth 7366

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay
open Woodjay
open Inkbird (Square Margins)
open Pinejay (Connected Compatible)
open Amberjay (mark)
open Stonjay (projection)
open Grayjay (point Fair)
open Rockjay (Flows)

def Criterion (L : List (Box d)) (p : Fin d → Bias) :=
  ∀ i j, i<j → BalancedPair (p i) (p j) (projection L i j)

theorem admit {L : List (Box d)} {p : Fin d → Bias} (h : Criterion L p) :
    Beachjay.Tests p (fun b => b∈L) := by
  intro i j n
  obtain ⟨Q,m,f⟩ := build (h i j n)
  refine ⟨Q,m.2,?_⟩
  rintro a s ⟨b,t,u,r⟩
  rw [Dawnfinch.select _ (m.1 a),f a (tag s) ⟨b,t,u,by rw [r]⟩]
  change _ = tilt (p i) a*(sign s*tilt (p j) (tag s))
  rw [Int.mul_left_comm]

theorem weighted {L : List (Box d)} {p : Fin d → Bias}
    (t : ∀ x, tally L x=k) (u : 0<k) (h : Criterion L p) : 2^d+(k-1)≤L.length :=
  Beachjay.weighted (admit h) u t

theorem strict {L : List (Box d)} {p : Fin d → Bias}
    (t : Double L) (h : Criterion L p) : 2^d<L.length :=
  Beachjay.strict (admit h) t

end Ternary.Copperjay
