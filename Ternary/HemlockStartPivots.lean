import Ternary.HemlockStartDistinct

/-! A repetition-free information set. -/
namespace Ternary.HemlockStart
open Cycle Lift
set_option maxHeartbeats 13130000
set_option maxRecDepth 13136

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
theorem once (n : Nat) : (windows n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨(fun t => by cases t),List.nodup_nil⟩
  | succ n ih =>
    rw [windows,List.nodup_append]
    refine ⟨triple _ _ _ (by decide) (by decide) (by decide) ih ih ih,pure _ ih,?_⟩
    intro x p
    simp only [List.mem_append] at p
    rcases p with (p|p)|p
    · exact apart (a:=some 0) (b:=none) (by decide) _ _ _ p
    · exact apart (a:=some 1) (b:=none) (by decide) _ _ _ p
    exact apart (a:=some 2) (b:=none) (by decide) _ _ _ p

def pivots : (n : Nat) → List (Win n)
  | 0 => [()]
  | n+1 => front (some 0) (windows n) ++ front (some 1) (pivots n) ++
      front (some 2) (pivots n)

theorem clean (n : Nat) : (pivots n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨(fun t => by cases t),List.nodup_nil⟩
  | succ n ih =>
    exact triple (some 0) (some 1) (some 2) (by decide) (by decide)
      (by decide) (once n) ih ih

end Ternary.HemlockStart
