import Ternary.TernEvenOwners

/-! Every line-even pattern is an admissible perturbation. -/
namespace Ternary.TernSign
open Cycle Lift
set_option maxHeartbeats 11620000
set_option maxRecDepth 11626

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
open TernEven (defect)
variable {F : Set n} {s : Bool} {Q : List (Box n)}
theorem perturb (u : Visible L (comp X)) (v : Visible L F) :
    Visible L (comp (add X F)) := by
  have eq : comp (add X F)=add (comp X) F := by
    funext x
    simp [comp,add]
  rw [eq]
  exact TernLabel.plus u v

theorem cover (h : Double L) (p : L.Perm (M++R)) (s : Bool) (f : Even F) :
    Visible L (comp (add (defect L M s) F)) :=
  perturb (TernEven.opposite h p s) (TernTrace.anyField h f)

end Ternary.TernSign
