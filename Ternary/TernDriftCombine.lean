import Ternary.TernDriftBound

/-! The absolute correction from the number of all-pair occurrences. -/
namespace Ternary.TernDrift
open Cycle Lift
set_option maxHeartbeats 11560000
set_option maxRecDepth 11566

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
open TernTest (pairs)
theorem correction (p : Paired L) (u : Visible L X) (v : Live X) :
    2*dim X+(pairs L-2)+(2-pairs L)≤L.length := by
  have a := bounds p u v
  omega

theorem feedback (p : Paired L) (u : Visible L X) (v : Live X) :
    2*2^n+(pairs L-2)+(2-pairs L)≤L.length+2*rank (comp X) := by
  have a := correction p u v
  have b := IbisFour.balance X
  omega

end Ternary.TernDrift
