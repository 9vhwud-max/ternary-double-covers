import Ternary.AsphodelTransportRotate

/-! The two selected passes cost only two free coordinates. -/
namespace Ternary.AsphodelBalance
open Cycle Lift
set_option maxHeartbeats 15730000
set_option maxRecDepth 15736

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
theorem path_total (L : List (Box d)) (R : Nat) :
    quads (routeSum L R) ≤ 256*(R+1)^2*d^2*haze L := by
  rw [rotate]
  have h := sumI_mono (fun j => sumI_mono (two_passes L R j))
  simp only [axes_const] at h
  apply Nat.le_trans h
  grind

end Ternary.AsphodelBalance
