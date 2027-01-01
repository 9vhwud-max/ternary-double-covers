import Ternary.HemlockPressFree

/-! No two cycles agree at all pivots. -/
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
theorem turns (g : Gate) (p : Matches (pivots (n+1)) P Q) :
    Matches (pivots n) (left g P) (left g Q) ∧ Matches (pivots n) (right g P) (right g Q) := by
  have a := HemlockColors.first p
  constructor
  · intro w h
    have e : row P (some 1) w = row Q (some 1) w := by
      apply p
      change IbisWindow.push (some 1) w∈pivots (n+1)
      rw [pivots,List.mem_append,List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨w,h,rfl⟩))
    rw [left,left,a,e]
  intro w h
  have e : row P (some 2) w = row Q (some 2) w := by
    apply p
    change IbisWindow.push (some 2) w∈pivots (n+1)
    rw [pivots,List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨w,h,rfl⟩)
  rw [right,right,a,e]

theorem unique (p : Closed D F) (q : Closed D G) (s : Matches (pivots n) F G) :
    F=G := by
  induction n with
  | zero =>
    funext w
    cases w
    exact s _ (List.mem_singleton.mpr rfl)
  | succ n ih =>
    obtain ⟨g,D⟩ := D
    obtain ⟨h,b,c⟩ := (HemlockPeak.cycle g D F).mp p
    obtain ⟨t,r,u⟩ := (HemlockPeak.cycle g D G).mp q
    obtain ⟨l,k⟩ := turns g s
    have a := HemlockColors.first s
    exact HemlockSplit.separate g a (ih b r l) (ih c u k) (h.trans
      ((congrArg (diff D) a).trans t.symm))

end Ternary.HemlockPress
