import Ternary.SkylitRegionVolume

/-! A support bound that uses containment, not odd intersection. -/
namespace Ternary.SkylitRegion
open Cycle Lift
set_option maxHeartbeats 11670000
set_option maxRecDepth 11676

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
theorem lower (X : Set n) : 2^n*dim X≤mass X := by
  induction n with
  | zero => rw [start,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
  | succ n ih =>
    rw [mass,Nat.pow_succ,Nat.mul_assoc]
    have h := Nat.mul_le_mul_left (2^n) (SkylitCore.four X)
    simp only [Nat.mul_add] at h
    have e := ih (part X 0)
    have f := ih (part X 1)
    have g := ih (part X 2)
    have k := ih (core X)
    omega

theorem exposed (X : Set n) : 2^n*2^n≤mass (comp X)+2^n*rank X := by
  have a := lower (comp X)
  have b := IbisFour.balance (comp X)
  rw [IbisSlice.compComp] at b
  calc
    2^n*2^n=2^n*(dim (comp X)+rank X) := by rw [b]
    _≤_ := by rw [Nat.mul_add]; omega

end Ternary.SkylitRegion
