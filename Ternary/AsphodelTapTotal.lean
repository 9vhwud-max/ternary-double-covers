import Ternary.AsphodelTapExtend

/-! At most one extra payment at the parent. -/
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
theorem deposit (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) :
    latch L R k v ≤ slot L R v k + ask L v k := by
  by_cases e : axis v k=none
  · have r : put v k none=v := by rw [←e,put_back]
    rw [latch,r]
    have hh : band L R k v≤1 := Brant.bit _
    have a := Nat.mul_le_mul_right (ask L v k) hh
    omega
  rw [at_letter e]
  omega

theorem budget (L : List (Box d)) (R : Nat) (v : Window d) :
    sumI (fun k => latch L R k v) ≤ R+1 := by
  have hh := sumI_mono (fun k => deposit L R k v)
  rw [sumI_add] at hh
  exact Nat.le_trans hh (Nat.add_le_add (capR L R v) (capacity L v))

end Ternary.AsphodelTap
