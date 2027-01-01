import Ternary.SkylitSlotsFixed

/-! A singleton can use two copies of one tail; a pair cannot use its starred branch. -/
namespace Ternary.SkylitBudget
open Cycle Lift
set_option maxHeartbeats 11750000
set_option maxRecDepth 11756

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
open SkylitDark (Safe Demand debt)
open SkylitInside (total)
open SkylitPoint (volume)
open SkylitMass (share unit fee pick)
open SkylitSlots (marks)
theorem feeMono {f g : Fin 3 → Nat} (h : ∀ a, f a≤g a) (s : Side) :
    fee f s≤fee g s := by
  have t (a) : pick f s a≤pick g s a := by
    unfold pick
    split
    · exact h _
    · exact Nat.le_refl _
  exact Nat.add_le_add (Nat.add_le_add (t _) (t _)) (t _)

theorem one (P : Set (n+1)) (a : Fin 3) (b : Box n) :
    marks P (sig (n:=n+1) (.one a,b))≤2*marks (part P a) (sig b) := by
  rw [SkylitSlots.formula,SkylitMass.one,IbisSpan.short]
  have e := SkylitSlots.smaller (SkylitCore.smaller P a) (sig b)
  omega

theorem pair (P : Set (n+1)) (a : Fin 3) (b : Box n) :
    marks P (sig (n:=n+1) (.omitOne a,b))=
    fee (fun i => marks (part P i) (sig b)) (.omitOne a) := by
  rw [SkylitSlots.formula,IbisSpan.long,SkylitSlots.void,Nat.add_zero]

end Ternary.SkylitBudget
