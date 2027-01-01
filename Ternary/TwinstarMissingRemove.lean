import Ternary.TwinstarGateShort

/-! Deleted observations and strict subregions. -/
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
def less (Y X : Set n) := Incl Y X ∧ ∃ x, X x=true ∧ Y x=false

def off (X Y : Set n) := cap X (comp Y)

theorem mem : off X Y x=true ↔ X x=true ∧ Y x=false := by
  simp [off,IbisTilt.cap,comp]

theorem left (X Y : Set n) : Incl (off X Y) X :=
  fun _ h => (mem.mp h).1

theorem avoid (t : Incl Z X) (b : ∀ x, Z x=true → Y x=false) :
    Incl Z (off X Y) := fun x h => mem.mpr ⟨t x h,b x h⟩

theorem remove (t : X x=true) : less (off X (site x)) X := by
  refine ⟨left _ _,x,t,?_⟩
  simp [off,IbisTilt.cap,comp,IbisCases.atSite.mpr (show x=x from rfl)]

theorem smaller (t : less Y X) : (points Y).length<(points X).length := by
  have p : points Y=(points X).filter Y := by
    unfold points
    rw [List.filter_filter]
    congr 1
    funext z
    cases h : Y z with
    | false => simp
    | true => simp [t.1 z h]
  obtain ⟨x,a,b⟩ := t.2
  rw [p]
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro e
  have u := List.length_filter_eq_length_iff.mp e x (IbisRegion.mem.mpr a)
  rw [b] at u; contradiction

end Ternary.TwinstarMissing
