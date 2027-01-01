import Ternary.AsphodelSignalChildren

/-! Move one selected weight through resampling. -/
namespace Ternary.AsphodelSameAtom
open Cycle Lift
set_option maxHeartbeats 15680000
set_option maxRecDepth 15686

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
theorem slide (L : List (Box d)) (R : Nat) (k : Fin d) (f : Weight d) :
    Brant.tally (fun v => latch L R k v * inflate k f v) =
    4*Brant.tally (fun v => latch L R k v * f v) := by
  have he : (fun v => latch L R k v * inflate k f v) =
      inflate k (fun v => latch L R k v * f v) := by
    funext v
    simp only [inflate,child,sum3,unchanged,Nat.mul_add]
  rw [he]
  exact uniform_step k _

end Ternary.AsphodelSameAtom
