import Ternary.TwinstarMissingMinimal

/-! Exact restriction of the supply list. -/
namespace Ternary.TwinstarRobust
open Cycle Lift
set_option maxHeartbeats 11960000
set_option maxRecDepth 11966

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
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
theorem saved (t : Incl Y X) (L : List (Box n)) :
    keep (keep L X) Y=keep L Y := by
  unfold keep
  rw [List.filter_filter]
  congr 1
  funext b
  cases e : meets Y b with
  | false => simp
  | true =>
    obtain ⟨x,a,c⟩ := IbisSum.contact.mp e
    have k := IbisSum.contact.mpr ⟨x,t x a,c⟩
    simp [k]

theorem mono (t : Incl Y X) (L : List (Box n)) : price L Y≤price L X := by
  rw [IbisSum.exactPrice,IbisSum.exactPrice,←saved t]
  exact List.length_filter_le _ _

theorem allowed (h : Critical X L) (t : less Y X) : Test Y L := by
  intro Z a
  obtain ⟨b,x,c,d⟩ := t
  apply h.2 _ ⟨IbisTilt.trans a b,x,c,?_⟩
  cases f : Z x with
  | false => rfl
  | true => have k := a x f; rw [d] at k; contradiction

end Ternary.TwinstarRobust
