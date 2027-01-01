import Ternary.TwinstarLayerCylinder

/-! The visible layers control the entire lifted dimension. -/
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
theorem dimBound (P : Set (n+1)) : dim P≤2*dim (drop P) := by
  have a := SkylitCore.two P
  have b : dim (part P 0)≤dim (drop P) := IbisTilt.dimMono (IbisTilt.left _ _)
  have c : dim (part P 1)≤dim (drop P) := IbisTilt.dimMono (IbisTilt.right _ _)
  omega

theorem cylinderUpper (X : Set n) : dim (cylinder X)≤2*dim X := by
  have t := SkylitCore.two (cylinder X)
  rw [layer,layer] at t
  omega

end Ternary.TwinstarLayer
