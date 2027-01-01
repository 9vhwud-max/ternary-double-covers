import Ternary.SkylitRateExterior

/-! A deficient family leaves many whole dark windows outside any half-rank set. -/
namespace Ternary.SkylitRate
open Cycle Lift
set_option maxHeartbeats 11800000
set_option maxRecDepth 11806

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
theorem gap (p : Paired L) (u : L.length<2^n) (q : 2*rank Y≤2^n) :
    2^n≤2*debt L (comp Y) := by
  have h := coarse p Y
  have t := Nat.mul_le_mul_left (2^n)
    (show L.length+2*rank Y+1≤2^n+2^n by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add (2^n) (2^n)] at t
  omega

theorem avoid (p : Paired L) (u : L.length<2^n) (q : 2*rank Y≤2^n) :
    ∃ w, Dark L w ∧ Incl (through w) (comp Y) := by
  apply Classical.byContradiction
  intro v
  have e : Safe L (comp Y) :=
    fun w t d => v ⟨w,d,(SkylitSum.inside _ _).mp t⟩
  have b := gap p u q
  rw [SkylitDark.debtZero e,Nat.mul_zero] at b
  exact Nat.not_le_of_lt (Nat.pow_pos (by decide)) b

end Ternary.SkylitRate
