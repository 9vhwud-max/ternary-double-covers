import Ternary.TernSignPerturb

/-! A signed or ordinary defect cannot be repaired on a low-rank exception set. -/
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
theorem rankCost (h : Double L) (p : L.Perm (M++R)) (s : Bool) (f : Even F) :
    2*2^n+(pairs L-2)+(2-pairs L)≤L.length+2*rank (add (defect L M s) F) := by
  have j := TernCross.uniform h (cover h p s f)
  rwa [IbisSlice.compComp] at j

theorem obstruction (h : Double L) (p : L.Perm (M++R)) (s : Bool) (f : Even F)
    (z : L.length<2^n) (k : 2*rank Y≤2^n+(pairs L-2)+(2-pairs L)) :
    ∃ x, Y x=false ∧ defect L M s x ≠ F x := by
  apply Classical.byContradiction
  intro a
  have e : TernCross.Repairs L Y := by
    refine ⟨_,cover h p s f,?_⟩
    intro x b
    have u : defect L M s x=F x := Classical.byContradiction fun t => a ⟨x,b,t⟩
    simp [comp,add,u]
  exact Nat.not_le_of_lt z (TernCross.threshold h e k)

end Ternary.TernSign
