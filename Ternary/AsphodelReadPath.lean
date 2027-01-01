import Ternary.AsphodelFixedLift

/-! Keep the first selected line up to the source. -/
namespace Ternary.AsphodelRead
open Cycle Lift
set_option maxHeartbeats 15710000
set_option maxRecDepth 15716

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
/-- First move to the source line, and only then pay for a panel. -/
noncomputable def path (L : List (Box d)) (R : Nat) (i j k l : Fin d) (z : Window d) :=
  latch L R k z * inflate k (priced L R i j l) z

theorem carry (e : latch L R k z=1) (a : latch L R i (child z k t)=1) (j l : Fin d) :
    rain L i j l (child z k t) ≤ path L R i j k l z := by
  have u := lift_at L R k (priced L R i j l) z t
  rw [e,Nat.one_mul,priced,a,Nat.one_mul] at u
  simpa only [path,e,Nat.one_mul] using u

end Ternary.AsphodelRead
