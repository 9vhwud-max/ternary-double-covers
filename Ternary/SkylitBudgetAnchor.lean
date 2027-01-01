import Ternary.SkylitBudgetBranches

/-! Each occurrence is charged only in proportion to its actual covered points. -/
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
theorem localCost (g : Box n) (X : Set n) : marks X (sig g)≤share g X := by
  induction n with
  | zero =>
    change bit (X IbisWide.origin)*1+0≤1*(bit (X IbisWide.origin && true)+0)
    simp
  | succ n ih =>
    obtain ⟨s,g⟩ := g
    rw [SkylitMass.formula]
    cases s with
    | one a =>
      rw [SkylitMass.factor,SkylitMass.one]
      exact Nat.le_trans (one _ _ _) (Nat.mul_le_mul_left _ (ih _ _))
    | omitOne a =>
      rw [SkylitMass.factor,Nat.one_mul,pair]
      exact feeMono (fun _ => ih _ _) _

end Ternary.SkylitBudget
