import Ternary.HemlockStartPivots

/-! Size of the universal pivot set. -/
namespace Ternary.HemlockColors
open Cycle Lift
set_option maxHeartbeats 13140000
set_option maxRecDepth 13146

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
theorem length (n : Nat) : 2*(pivots n).length=4^n+2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pivots,IbisWindow.front,List.length_append,List.length_map,IbisWindow.length,Nat.pow_succ]
    omega

def Matches (A : List (Win n)) (F G : Band n) :=
  ∀ w∈A, F w=G w

theorem first (h : Matches (pivots (n+1)) P Q) : row P (some 0)=row Q (some 0) := by
  funext w
  apply h
  change IbisWindow.push (some 0) w∈pivots (n+1)
  rw [pivots,List.mem_append,List.mem_append]
  exact Or.inl (Or.inl (List.mem_map.mpr ⟨w,IbisWindow.all w,rfl⟩))

end Ternary.HemlockColors
