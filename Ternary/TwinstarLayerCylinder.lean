import Ternary.SkylitPortConverse

/-! An unrestricted extra letter for the support but only two letters for representatives. -/
namespace Ternary.TwinstarLayer
open Cycle Lift
set_option maxHeartbeats 11840000
set_option maxRecDepth 11846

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
def cylinder (X : Set n) : Set (n+1) := fun z => X (rest z)

def drop (P : Set (n+1)) := cup (part P 0) (part P 1)

theorem layer (X : Set n) (a : Fin 3) : part (cylinder X) a=X := by
  funext x
  simp [cylinder,part]

theorem dropSub (p : Incl P (cylinder X)) : Incl (drop P) X := by
  have t (a : Fin 3) : Incl (part P a) X := by
    intro x e
    rw [←layer X a]
    exact p (grow a x) e
  exact IbisTilt.join (t 0) (t 1)

end Ternary.TwinstarLayer
