import Ternary.HemlockSplitRecover

/-! The first channel and two decoded channels. -/
namespace Ternary.HemlockRing
open Cycle Lift
set_option maxHeartbeats 13090000
set_option maxRecDepth 13096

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
theorem projection (g : Gate) (F H K R : Band n) :
    row (form g F H K R) (some 0)=F ∧ left g (form g F H K R)=H ∧
    right g (form g F H K R)=K := by
  have a : ∀ a b : Bool, (a ^^ (a ^^ b))=b := by decide
  exact ⟨rfl,funext fun w => a (g.l && F w) (H w),funext fun w => a (g.r && F w) (K w)⟩

theorem pull (g : Gate) (D : Gates n) (P : Band (n+1)) :
    row (diff (n:=n+1) (g,D) P) (some 0) =
      fun w => parts g P w ^^ diff D (row P (some 0)) w := by
  funext w
  change ((true && parts g P w) ^^ diff D (row P (some 0)) w) = _
  simp

end Ternary.HemlockRing
