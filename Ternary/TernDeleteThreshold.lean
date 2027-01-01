import Ternary.TernDeleteCost

/-! A necessary cost for every attempted feedback in an unrestricted counterexample. -/
namespace Ternary.TernDelete
open Cycle Lift
set_option maxHeartbeats 11650000
set_option maxRecDepth 11656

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
open TernUnion (correction)
theorem enough (h : Double L) (p : L.Perm (M++R)) (e : Even F)
    (t : Fits L M Q s F Y) (a : 2*(Q.length+rank Y)≤2^n+correction L Q) :
    2^n≤L.length := by
  have u := costBound h p e t
  omega

theorem fails (h : Double L) (p : L.Perm (M++R)) (e : Even F)
    (z : L.length<2^n) (s : Bool) (a : 2*(Q.length+rank Y)≤2^n+correction L Q) :
    ∃ x, Y x=false ∧ (defect L M s x ^^ F x)≠shade Q x := by
  apply Classical.byContradiction
  intro d
  have t : Fits L M Q s F Y := fun x b => Classical.byContradiction fun g => d ⟨x,b,g⟩
  exact Nat.not_le_of_lt z (enough h p e t a)

end Ternary.TernDelete
