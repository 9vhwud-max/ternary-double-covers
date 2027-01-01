import Ternary.AsphodelLowCeiling

/-! Extend the line indicator through the star parent. -/
namespace Ternary.AsphodelTap
open Cycle Lift
set_option maxHeartbeats 15660000
set_option maxRecDepth 15666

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
/-- The same line indicator, also at the star. -/
noncomputable def latch (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) :=
  band L R k v * ask L (put v k none) k

theorem unchanged (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) (a : Cut) :
    latch L R k (put v k a)=latch L R k v := by
  simp only [latch,band,crest,child,put_twice]

theorem at_letter (e : axis v k≠none) :
    slot L R v k=latch L R k v := by
  simp only [slot,tick,ite_eq_right e,latch]

end Ternary.AsphodelTap
