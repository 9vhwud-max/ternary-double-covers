import Ternary.AsphodelReadStrike

/-! Resample the moving line, then the column. -/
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
noncomputable def routeSum (L : List (Box d)) (R : Nat) : Quad d :=
  fun i j k l => Brant.tally (path L R i j k l)

theorem two_passes (L : List (Box d)) (R : Nat) (j l : Fin d) :
    sumI (fun i => sumI (fun k => routeSum L R i j k l)) ≤
      4*((R+1)*(4*((R+1)*(16*haze L)))) := by
  have p := sumI_mono (fun i => through L R (priced L R i j l))
  rw [sumI_mul,sumI_mul] at p
  exact Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (priced_sum L R j l)))

end Ternary.AsphodelTransport
