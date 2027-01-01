import Ternary.AsphodelAlignmentSum

/-! Cap a local depth by its actual cost. -/
namespace Ternary.AsphodelLock
open Cycle Lift
set_option maxHeartbeats 15750000
set_option maxRecDepth 15756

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
open AsphodelAlignment
noncomputable def high (L : List (Box d)) (R q : Nat) : Charge d :=
  fun i k l z => test (q < strain L R i k l z)

theorem beyond (u q : Nat) : q*test (q<u) ≤ u := by
  by_cases p : q<u
  · rw [yes p,Nat.mul_one]
    exact Nat.le_of_lt p
  rw [no p,Nat.mul_zero]
  exact Nat.zero_le _

end Ternary.AsphodelLock
