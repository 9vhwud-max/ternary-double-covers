import Ternary.AsphodelProfileSwap

/-! Expose the selected column as the last resampling. -/
namespace Ternary.AsphodelProfile
open Cycle Lift
set_option maxHeartbeats 15690000
set_option maxRecDepth 15696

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
theorem outmost (L : List (Box d)) (i j l : Fin d) :
    rain L i j l=inflate i (sweep [j,l] (storm L)) := by
  change inflate l (inflate j (inflate i (storm L)))=inflate i (inflate l (inflate j (storm L)))
  rw [swap_axes j i,swap_axes l i]

end Ternary.AsphodelProfile
