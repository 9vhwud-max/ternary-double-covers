import Ternary.AsphodelCostTangent

/-! Count all columns for a fixed owner. -/
namespace Ternary.AsphodelCouple
open Cycle Lift
set_option maxHeartbeats 15840000
set_option maxRecDepth 15846

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
open AsphodelMarks
open AsphodelPaths
open AsphodelHome
open AsphodelCost
noncomputable def colourSum (L : List (Box d)) (R q : Nat) (t : Ink)
    (z : Window d) (b : Box d) :=
  sumI (height L R q t z b)

noncomputable def localCost (L : List (Box d)) (R q : Nat) (z : Window d) :=
  sumI (faults L R q z)

theorem one_colour (h : Double L) (R q s : Nat) (t : Ink) (z : Window d)
    (b : Box d) :
    108*s^2*colourSum L R q t z b ≤
      108*d*s^3 + 96*q*(loadR L R z)^3 + 81*s*localCost L R q z := by
  have a := sumI_mono (one_column L R q s t z b)
  simp only [sumI_mul,sumI_add,axes_const] at a
  have e := survivors h R q t z b
  unfold colourSum localCost
  grind

end Ternary.AsphodelCouple
