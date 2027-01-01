import Ternary.TwinstarMissingRemove

/-! A point-minimal obstruction inside any failed test. -/
namespace Ternary.TwinstarMissing
open Cycle Lift
set_option maxHeartbeats 11950000
set_option maxRecDepth 11956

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
def Critical (X : Set n) (L : List (Box n)) :=
  price L X<dim X ∧ ∀ Y, less Y X → dim Y≤price L Y

theorem shrink (L : List (Box n)) (X : Set n) (h : price L X<dim X) :
    ∃ Y, Incl Y X ∧ Critical Y L := by
  by_cases t : ∀ Y, less Y X → dim Y≤price L Y
  · exact ⟨X,IbisTilt.refl _,h,t⟩
  have a : ∃ Y, less Y X ∧ price L Y<dim Y := by
    apply Classical.byContradiction
    intro z
    exact t fun Y u => Nat.le_of_not_lt fun v => z ⟨Y,u,v⟩
  obtain ⟨Y,u,v⟩ := a
  obtain ⟨Z,b,c⟩ := shrink L Y v
  exact ⟨Z,IbisTilt.trans b u.1,c⟩
termination_by (points X).length
decreasing_by exact smaller u

theorem existsCritical (h : ¬Test X L) :
    ∃ Y, Incl Y X ∧ Critical Y L := by
  apply Classical.byContradiction
  intro f
  apply h
  intro Z t
  apply Nat.le_of_not_lt
  intro u
  obtain ⟨Y,v,w⟩ := shrink L Z u
  exact f ⟨Y,IbisTilt.trans v t,w⟩

end Ternary.TwinstarMissing
