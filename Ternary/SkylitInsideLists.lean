import Ternary.SkylitSumTest

/-! The recursive mass counts the actual windows, not point reads. -/
namespace Ternary.SkylitInside
open Cycle Lift
set_option maxHeartbeats 11690000
set_option maxRecDepth 11696

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open SkylitCore (core)
open SkylitSum (enclosed through)
open SkylitRegion (mass)
def total (f : Win n → Nat) := ((windows n).map f).sum

theorem branches (f : Win (n+1) → Nat) :
    total f=total (fun w : Win n => f (some 0,w))+
    total (fun w : Win n => f (some 1,w))+
    total (fun w : Win n => f (some 2,w))+
    total (fun w : Win n => f (none,w)) := by
  unfold total
  rw [windows]
  simp only [List.map_append,List.sum_append,IbisWindow.front,List.map_map,
    Function.comp_def,IbisWindow.push]

theorem counted (X : Set n) : total (fun w => bit (enclosed X w))=mass X := by
  induction n with
  | zero => change bit (X IbisWide.origin)+0=_; rw [Nat.add_zero]; rfl
  | succ n ih =>
    rw [branches,mass]
    simp only [enclosed,ih]

end Ternary.SkylitInside
