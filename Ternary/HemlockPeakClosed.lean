import Ternary.HemlockPeakEmpty

/-! Splitting cycles into two smaller cycles and a free channel. -/
namespace Ternary.HemlockPeak
open Cycle Lift
set_option maxHeartbeats 13100000
set_option maxRecDepth 13106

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
theorem cycle (g : Gate) (D : Gates n) (P : Band (n+1)) :
    Closed (n:=n+1) (g,D) P ↔
      parts g P=diff D (row P (some 0)) ∧ Closed D (left g P) ∧ Closed D (right g P) := by
  have t := HemlockRing.carry g D P
  have a : parts g (diff (n:=n+1) (g,D) P)=diff D (parts g P) :=
    funext (HemlockEdge.cancel D g P)
  rw [equal (n:=n+1) (D:=(g,D)) (F:=P),test (n:=n) g,HemlockRing.pull g D P,t.1,t.2,a]
  constructor
  · rintro ⟨q,h,k,_⟩
    refine ⟨?_,equal.mpr h,equal.mpr k⟩
    funext w
    exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ (congrFun q w)
  rintro ⟨q,h,k⟩
  rw [q]
  exact ⟨by funext w; simp [vac],equal.mp h,equal.mp k,equal.mp (HemlockEdge.twice _ _)⟩

theorem assemble (g : Gate) (D : Gates n) (F : Band n) (h : Closed D H) (k : Closed D K) :
    Closed (n:=n+1) (g,D) (form g F H K (diff D F)) := by
  have t := HemlockRing.projection g F H K (diff D F)
  rw [cycle,HemlockSplit.out,t.1,t.2.1,t.2.2]
  exact ⟨rfl,h,k⟩

end Ternary.HemlockPeak
