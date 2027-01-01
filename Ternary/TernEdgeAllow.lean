import Ternary.TernEdgeMask

/-! Padding by doubled occurrences preserves point parity and every earlier visible pattern. -/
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
theorem parity (p : Paired L) (Q : List (Box n)) : Paired (pad L Q) := by
  intro x
  have u := p x
  simp only [tally,pad,List.map_append,List.sum_append] at u ⊢
  omega

theorem inheritProbe (u : Visible L X) (Q : List (Box n)) : Visible (pad L Q) X :=
  TernLabel.expand (fun _ w => List.mem_append_left _ w) u

theorem permit (u : Visible L (comp X)) (Q : List (Box n)) :
    Visible (pad L Q) (comp (add X (shade Q))) := by
  apply TernSign.perturb (inheritProbe u Q)
  exact TernLabel.cut (fun _ e => List.mem_append_right _ (List.mem_append_left _ e))

end Ternary.TernEdge
