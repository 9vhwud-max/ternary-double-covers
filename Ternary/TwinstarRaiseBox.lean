import Ternary.TwinstarLayerDimensions

/-! Extending every occurrence over the first two letters only. -/
namespace Ternary.TwinstarRaise
open Cycle Lift
set_option maxHeartbeats 11850000
set_option maxRecDepth 11856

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
def raiseBox (g : Box n) : Box (n+1) := (.omitOne 2,g)

def raise (L : List (Box n)) := L.map raiseBox

theorem fixed (g : Box n) (a : Fin 3) (x : Pt n) :
    sig (raiseBox g) (grow a x)=true ↔ a≠2 ∧ sig g x=true := by
  rw [IbisBound.test (g:=raiseBox g),IbisBound.test]
  have h := IbisBound.head (.omitOne 2) g a x
  change hit (raiseBox g) (point (grow a x))=_ at h
  rw [h]
  by_cases v : a=2 <;> simp [v,Side.hit]

theorem split {z : Pt (n+1)} (h : sig (raiseBox g) z=true) :
    (z 0=0 ∨ z 0=1) ∧ sig g (rest z)=true := by
  rw [←TraceShell.parts z] at h
  obtain ⟨u,p⟩ := (fixed _ _ _).mp h
  exact ⟨by omega,p⟩

end Ternary.TwinstarRaise
