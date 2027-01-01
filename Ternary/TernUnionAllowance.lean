import Ternary.TernEdgeAllow

/-! Padding has a single absolute parity correction. -/
namespace Ternary.TernUnion
open Cycle Lift
set_option maxHeartbeats 11640000
set_option maxRecDepth 11646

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
def correction (L : List (Box n)) (Q : List (Box n)) :=
  (pairs L+2*pairs Q-2)+(2-(pairs L+2*pairs Q))

theorem allowed (p : Paired L) (l : 2≤L.length) (u : Visible L (comp X)) :
    2*2^n+(pairs L-2)+(2-pairs L)≤L.length+2*rank X := by
  by_cases v : Live (comp X)
  · have j := TernDrift.feedback p u v
    rwa [IbisSlice.compComp] at j
  have e : X=IbisPrice.full n := by
    rw [←IbisSlice.compComp X,IbisNonzero.dead v]
    rfl
  rw [e,IbisPrice.whole]
  have a := TernCross.all L
  omega

end Ternary.TernUnion
