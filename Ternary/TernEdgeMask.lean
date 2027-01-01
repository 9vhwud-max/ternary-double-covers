import Ternary.TernSignObstruction

/-! One extra box consumes exactly two occurrence slots. -/
namespace Ternary.TernEdge
open Cycle Lift
set_option maxHeartbeats 11630000
set_option maxRecDepth 11636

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
theorem append (L M : List (Box n)) : pairs (L++M)=pairs L+pairs M := by
  simp [pairs]

def pad (L Q : List (Box n)) := L++(Q++Q)

theorem price (L Q : List (Box n)) :
    (pad L Q).length=L.length+2*Q.length ∧
    pairs (pad L Q)=pairs L+2*pairs Q := by
  unfold pad
  rw [append,append,List.length_append,List.length_append]
  omega

end Ternary.TernEdge
