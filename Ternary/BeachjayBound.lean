import Ternary.BeachjayMenu

/-! It suffices to check one weighted matrix per ordered axis pair. -/
namespace Ternary.Beachjay
open Cycle Lift
set_option maxHeartbeats 7330000
set_option maxRecDepth 7336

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

def Tests (p : Fin d → Bias) (P : Family d) :=
  ∀ i j, i<j → Edge (tilt (p i)) (active (p j)) (sidePair P i j)

theorem valid (p q : Bias) {R : Hue → Side → Prop}
    (h : Edge (tilt p) (active q) R) (s t : Flag) :
    Edge ((menu p).test s).step ((menu q).test t) R := by
  cases s with
  | none =>
    cases t with
    | none => exact h
    | some a =>
      refine ⟨fun _ _ => 0,fun _ => rfl,?_⟩
      intro u v _
      simp [dot,menu,tests,fixed]
  | some a =>
    refine ⟨fun _ _ => 0,fun _ => rfl,?_⟩
    intro u v _
    simp [dot,menu,tests,fixed]

theorem compatible {p : Fin d → Bias} {P : Family d} (h : Tests p P) :
    Limejay.Fits (install p) P := by
  intro r i j n
  rw [access,access]
  exact valid _ _ (h i j n) _ _

theorem weighted {p : Fin d → Bias} {L : List (Box d)}
    (h : Tests p (fun b => b∈L)) (q : 0<k) (t : ∀ x, tally L x=k) :
    2^d+(k-1)≤L.length :=
  Limejay.lower (compatible h) (fun _ z => z) q t

theorem strict {p : Fin d → Bias} {L : List (Box d)}
    (h : Tests p (fun b => b∈L)) (t : Double L) : 2^d<L.length :=
  Limejay.strict (compatible h) t

end Ternary.Beachjay
