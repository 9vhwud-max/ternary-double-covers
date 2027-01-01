import Ternary.AsphodelProfileOutside

/-! Charge a three-axis slice to its selected column. -/
namespace Ternary.AsphodelFixed
open Cycle Lift
set_option maxHeartbeats 15700000
set_option maxRecDepth 15706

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
noncomputable def priced (L : List (Box d)) (R : Nat) (i j l : Fin d) (v : Window d) :=
  latch L R i v * rain L i j l v

theorem priced_sum (L : List (Box d)) (R : Nat) (j l : Fin d) :
    sumI (fun i => Brant.tally (priced L R i j l)) ≤ 4*((R+1)*(16*haze L)) := by
  have b := through L R (sweep [j,l] (storm L))
  rw [show Brant.tally (sweep [j,l] (storm L))=16*haze L from uniform_sweep ..] at b
  have he (i : Fin d) : priced L R i j l = fun v =>
      latch L R i v * inflate i (sweep [j,l] (storm L)) v := by
    funext v
    rw [priced,outmost]
  simp only [he]
  exact b

end Ternary.AsphodelFixed
