import Ternary.AsphodelColumnSource

/-! Keep only lines with three low-degree children. -/
namespace Ternary.AsphodelLow
open Cycle Lift
set_option maxHeartbeats 15650000
set_option maxRecDepth 15656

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
/-- Retain a line only when all three letter positions pass the cut. -/
noncomputable def band (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) :=
  test (crest L k v ≤ R)

noncomputable def slot (L : List (Box d)) (R : Nat) (v : Window d) (k : Fin d) :=
  band L R k v * tick L v k

noncomputable def loadR (L : List (Box d)) (R : Nat) (v : Window d) :=
  sumI (slot L R v)

theorem slot_le (L : List (Box d)) (R : Nat) (v : Window d) (k : Fin d) :
    slot L R v k ≤ tick L v k := by
  unfold slot band
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (tick L v k) (Brant.bit (crest L k v≤R))

theorem whole (L : List (Box d)) (R : Nat) (v : Window d) :
    loadR L R v ≤ degree L v := sumI_mono (slot_le L R v)

end Ternary.AsphodelLow
