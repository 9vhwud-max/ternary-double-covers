import Ternary.HemlockLiftedBuild

/-! Positive-depth cycles have deeper primitives. -/
namespace Ternary.HemlockLifted
open Cycle Lift
set_option maxHeartbeats 13120000
set_option maxRecDepth 13126

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
open HemlockPeak (vac)
variable {k : Nat}
open HemlockTurn (level Deep)
theorem primitive (t : 0<k) (p : Closed D F) (h : Deep k F) :
    ∃ G, diff D G=F ∧ Deep (k+1) G := by
  induction n with
  | zero =>
    refine ⟨vac _,?_,fun _ _ => rfl⟩
    funext w
    exact (h w t).symm
  | succ n ih =>
    obtain ⟨g,D⟩ := D
    obtain ⟨_,l,r⟩ := (HemlockPeak.cycle g D F).mp p
    obtain ⟨m,u,v⟩ := HemlockTurn.down g h
    obtain ⟨H,a,b⟩ := ih l u
    obtain ⟨K,c,d⟩ := ih r v
    exact ⟨_,lift g D p a c,HemlockTurn.lift g m b d⟩

end Ternary.HemlockLifted
