import Ternary.TernOddSum

/-! Two defect patterns on a single list of actual occurrences. -/
namespace Ternary.TernEven
open Cycle Lift
set_option maxHeartbeats 11610000
set_option maxRecDepth 11616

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
open TernLabel (pattern)
open TernOdd (ink minus neg)
variable {R : List (Box n)}
def defect (L M : List (Box n)) (s : Bool) : Set n :=
  if s then add (ink L) (shade M) else comp (shade M)

theorem good (h : Double L) (M : List (Box n)) (s : Bool) :
    comp (defect L M s)=pattern L M s := by
  cases s
  · exact IbisSlice.compComp _
  funext x
  simp [defect,pattern,TernOdd.exactSum h,comp,add]

theorem opposite (h : Double L) (t : L.Perm (M++R)) (s : Bool) :
    Visible L (comp (defect L M s)) := by
  rw [good h]
  exact TernLabel.perm (TernShift.even h) t s

end Ternary.TernEven
