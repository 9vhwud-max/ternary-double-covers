import Ternary.SkylitMeasureSharp

/-! One extra contact, and the criterion for a closed set in a tight case. -/
namespace Ternary.SkylitMeasure
open Cycle Lift
set_option maxHeartbeats 11790000
set_option maxRecDepth 11796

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
open SkylitSide (budget outlay)
open SkylitBound (loss Cross)
theorem strict (h : Demand L X r) (p : Cross L X) : r*dim X<price L X := by
  have u := sharp h
  have v := SkylitBound.positive p
  have a : 2^n*(r*dim X)<2^n*price L X := by omega
  exact Nat.lt_of_mul_lt_mul_left a

theorem tight (h : Demand L X r) (t : price L X=r*dim X) :
    ¬Cross L X ∧ loss L X=0 ∧ mass X=2^n*dim X ∨ r=0 := by
  have u : ¬Cross L X := fun v => Nat.ne_of_lt (strict h v) t.symm
  by_cases a : r=0
  · exact Or.inr a
  refine Or.inl ⟨u,SkylitBound.closed u,Nat.le_antisymm ?_ (SkylitRegion.lower _)⟩
  have m := SkylitSide.pay h
  have b := SkylitSide.inside L X
  have c := SkylitBound.balance L X
  rw [t,Nat.mul_left_comm] at c
  apply Nat.le_of_mul_le_mul_left _ (show 0<r by omega)
  omega

end Ternary.SkylitMeasure
