import Ternary.AsphodelLowSelect

/-! The retained count is bounded even at a high-degree child. -/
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
theorem shut (hv : R < degree L v) (k : Fin d) : slot L R v k=0 := by
  by_cases e : axis v k=none
  · simp [slot,tick,e]
  have hh : ¬ crest L k v ≤ R := Nat.not_le.mpr (Nat.lt_of_lt_of_le hv (crest_ge L e))
  rw [slot,band,Brant.no hh,Nat.zero_mul]

theorem capR (L : List (Box d)) (R : Nat) (v : Window d) : loadR L R v ≤ R := by
  by_cases e : degree L v ≤ R
  · exact Nat.le_trans (whole L R v) e
  rw [loadR,funext (shut (Nat.lt_of_not_ge e)),sumI_zero]
  exact Nat.zero_le _

end Ternary.AsphodelLow
