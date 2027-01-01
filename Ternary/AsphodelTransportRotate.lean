import Ternary.AsphodelTransportTwice

/-! Put the two unpriced coordinates on the outside. -/
namespace Ternary.AsphodelTransport
open Cycle Lift
set_option maxHeartbeats 15720000
set_option maxRecDepth 15726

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
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
open AsphodelNeighbors
open AsphodelMove (strike)
open AsphodelClash (localized)
open scoped Classical
open Tigerfinch Grayhood Topaza
open AsphodelLow
open AsphodelTap
open AsphodelSignal
open AsphodelSameAtom
open AsphodelProfile
open AsphodelFixed
open AsphodelRead
theorem rotate (F : Quad d) :
    quads F=sumI (fun j => sumI (fun l => sumI (fun i => sumI (fun k => F i j k l)))) := by
  rw [←swap_rows F]
  apply axis_eq
  intro j
  exact (roll (fun i k l => F i j k l)).symm

end Ternary.AsphodelTransport
