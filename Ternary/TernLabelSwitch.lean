import Ternary.TernLabelAdd

/-! All occurrence cuts and both translates by the canonical signed pattern. -/
namespace Ternary.TernLabel
open Cycle Lift
set_option maxHeartbeats 11580000
set_option maxRecDepth 11586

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
def pattern (L M : List (Box n)) (s : Bool) :=
  if s then add (level L) (shade M) else shade M

theorem cut (t : ∀ b ∈ M, b ∈ L) : Visible L (shade M) :=
  expand t fun _ h => dark h

theorem both (p : Paired L) (t : ∀ b ∈ M, b ∈ L) (s : Bool) :
    Visible L (pattern L M s) := by
  cases s
  · exact cut t
  · exact plus (TernShift.visible p) (cut t)

theorem perm {R : List (Box n)} (p : Paired L) (q : L.Perm (M++R)) (s : Bool) :
    Visible L (pattern L M s) :=
  both p (fun _ z => q.mem_iff.mpr (List.mem_append_left R z)) s

end Ternary.TernLabel
