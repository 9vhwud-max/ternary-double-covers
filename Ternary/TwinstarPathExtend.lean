import Ternary.TwinstarPathReduction

/-! Extending the punctured basis by the prescribed observation. -/
namespace Ternary.TwinstarPath
open Cycle Lift
set_option maxHeartbeats 11980000
set_option maxRecDepth 11986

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
open TwinstarRobust (localRank lost)
theorem witness (t : Total (Supported X) (x::A)) (a : A.length<dim X) :
    ∃ F, Supported X F ∧ F x=true ∧ Null A F := by
  apply Classical.byContradiction
  intro e
  have v : Total (Supported X) A := by
    intro F u p
    apply t F u
    intro z b
    rcases List.mem_cons.mp b with j | j
    · rw [j]
      cases c : F x with
      | false => rfl
      | true => exact False.elim (e ⟨F,u,c,p⟩)
    exact p z j
  obtain ⟨B,g,_,b⟩ := IbisFour.basis X
  have h := TraceField.compare (IbisSharp.linear X) g v
  omega

theorem extend (s : Selection (off X (site x)) L A) (a : A.length<dim X) :
    Free (Supported X) (x::A) ∧ Total (Supported X) (x::A) :=
  ⟨⟨witness (finish s.2.2.1) a,lift s.2.1⟩,finish s.2.2.1⟩

end Ternary.TwinstarPath
