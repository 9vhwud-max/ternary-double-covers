import Ternary.AsphodelAlignmentColumn

/-! Aggregate the two-path strain over all triples. -/
namespace Ternary.AsphodelAlignment
open Cycle Lift
set_option maxHeartbeats 15740000
set_option maxRecDepth 15746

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
open AsphodelTransport
open AsphodelBalance
theorem strain_total (L : List (Box d)) (R : Nat) :
    triples (total3D (strain L R)) ≤ 512*(R+1)^2*d^2*haze L := by
  have a := gross L R
  rw [last_row] at a
  have e : total3D (strain L R)=fun i k l => sumI (fun j => twoWay L R i j k l) :=
    funext (fun i => funext (fun k => funext (strain_at L R i k)))
  rw [e]
  exact a

end Ternary.AsphodelAlignment
