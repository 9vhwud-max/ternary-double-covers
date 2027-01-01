import Ternary.SkylitMassSplit

/-! The common normalization is the reciprocal of actual box volume. -/
namespace Ternary.SkylitAnchor
open Cycle Lift
set_option maxHeartbeats 11730000
set_option maxRecDepth 11736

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
theorem whole (g : Box n) : share g (full n)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,g⟩ := g
    rw [SkylitMass.formula,Nat.pow_succ]
    simp only [IbisSlice.partFull,ih]
    cases s with
    | one b => rw [SkylitMass.one,SkylitMass.factor,Nat.mul_comm]
    | omitOne b => rw [SkylitMass.two,SkylitMass.factor,Nat.one_mul]; omega

theorem exactVolume (g : Box n) : unit g*volume (sig g)=2^n := by
  have e : cap (full n) (sig g)=sig g := by funext x; simp [cap,full]
  have q := whole g
  rwa [share,e] at q

theorem pieces (g : Box n) (X : Set n) :
    share g X+share g (comp X)=2^n := by
  rw [share,share,←Nat.mul_add,SkylitPoint.split,exactVolume]

end Ternary.SkylitAnchor
