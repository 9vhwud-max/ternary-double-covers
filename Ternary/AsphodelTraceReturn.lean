import Ternary.AsphodelTraceSupply

/-! A paired mark at the third letter must return. -/
namespace Ternary.AsphodelTrace
open Cycle Lift
set_option maxHeartbeats 15510000
set_option maxRecDepth 15516

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
theorem third_missing (P : Ink → Window d) (hv : ∀ u, axis (P u) j=some u)
    (g : isPair (axis b j)=1) (hu : b∈units L (P u)) (hy : b∈units L (P y))
    (uy : u≠y) (ur : u≠r) (yr : y≠r) (hr : e∈units L (P r)) : b≠e := by
  have t := three_ink uy ur yr (skip hu g (hv u)) (skip hy g (hv y))
  intro eq
  subst e
  exact skip hr g (hv r) t

theorem side_return (P : Ink → Window d)
    (step : ∀ r s, child (P r) j s=P s) (uy : u≠y)
    (g : isPair (axis b j)=1) (hr : b∈units L (P r)) :
    b∈units L (P u) ∨ b∈units L (P y) := by
  by_cases e : omission (axis b j)=u
  · right
    rw [←step r y]
    exact carry_letter hr g (by rw [e]; exact uy)
  left
  rw [←step r u]
  exact carry_letter hr g e

end Ternary.AsphodelTrace
