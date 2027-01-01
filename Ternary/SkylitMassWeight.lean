import Ternary.SkylitPointPositive

/-! Normalizing each occurrence to unit mass after dividing by the common scale. -/
namespace Ternary.SkylitMass
open Cycle Lift
set_option maxHeartbeats 11720000
set_option maxRecDepth 11726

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
def factor : Side → Nat
  | .one _ => 2
  | .omitOne _ => 1

def unit : {n : Nat} → Box n → Nat
  | 0, _ => 1
  | _+1, g => factor g.1*unit g.2

def share (g : Box n) (X : Set n) := unit g*volume (cap X (sig g))

theorem positive (g : Box n) : 0<unit g := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [unit]
    exact Nat.mul_pos (by cases g.1 <;> simp [factor]) (ih g.2)

theorem fixed (P : Set (n+1)) (s : Side) (g : Box n) (a : Fin 3) :
    unit g*volume (part (cap P (sig (n:=n+1) (s,g))) a)=
      if s.hit a=1 then share g (part P a) else 0 := by
  change unit g*volume (cap (part P a) (part (sig (n:=n+1) (s,g)) a))=_
  rw [IbisBound.split]
  split
  · rfl
  · have t : cap (part P a) (IbisPrice.nil n)=IbisPrice.nil n := by
      funext x; simp [cap,IbisPrice.nil]
    rw [t,SkylitPoint.void,Nat.mul_zero]

end Ternary.SkylitMass
