import Ternary.TwinstarTestPartition

/-! A supported field in either visible layer extends to a common field. -/
namespace Ternary.TwinstarLabel
open Cycle Lift
set_option maxHeartbeats 11880000
set_option maxRecDepth 11886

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
open TwinstarLayer (cylinder drop)
open TwinstarRaise (raiseBox raise)
open TwinstarPair (TwinTest)
open TwinstarTest (Routed)
theorem extend (a : Fin 3) (h : Supported X Y) : Supported (cylinder X) (send a Y) := by
  refine ⟨IbisCarry.even _ h.1,?_⟩
  intro z u
  rw [send]
  split
  · rfl
  exact h.2 _ u

theorem passes (t : Total (Supported (cylinder X)) U)
    (a : Fin 3) (h : Supported X Y) (p : Null U (send a Y)) : ∀ x, Y x=false := by
  intro x
  have u := t _ (extend a h) p
  by_cases e : a=0
  · have v := u (grow 1 x)
    rwa [IbisCarry.other (by omega : (1 : Fin 3)≠a)] at v
  have v := u (grow 0 x)
  rwa [IbisCarry.other (Ne.symm e)] at v

end Ternary.TwinstarLabel
