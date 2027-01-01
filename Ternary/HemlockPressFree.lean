import Ternary.HemlockColorsExtend

/-! Independent readings of window cycles. -/
namespace Ternary.HemlockPress
open Cycle Lift
set_option maxHeartbeats 13150000
set_option maxRecDepth 13156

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
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
theorem choose (D : Gates n) (e : A.Nodup) (s : ∀ w∈A, w∈pivots n) :
    Free (Closed D) A := by
  classical
  induction A with
  | nil => exact True.intro
  | cons w A ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp e
    obtain ⟨G,p,q⟩ := HemlockColors.interpolate D (fun z => decide (z=w))
    refine ⟨⟨_,p,?_,?_⟩,ih t (fun z r => s z (List.mem_cons_of_mem _ r))⟩
    · rw [q w (s w (by simp))]
      simp
    intro z r
    have v : z≠w := fun a => h (a ▸ r)
    rw [q z (s z (List.mem_cons_of_mem _ r))]
    simp [v]

theorem free (D : Gates n) : Free (Closed D) (pivots n) :=
  choose D (HemlockStart.clean n) (fun _ e => e)

end Ternary.HemlockPress
