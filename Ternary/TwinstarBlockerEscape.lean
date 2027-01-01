import Ternary.TwinstarMajorityErase

/-! Dark windows outside every inexpensive local patch. -/
namespace Ternary.TwinstarBlocker
open Cycle Lift
set_option maxHeartbeats 12220000
set_option maxRecDepth 12226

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
open TwinstarGraph (Every Rooted)
open TraceList (Linear)
variable {V J : Set n → Prop} {F G : Set n}
open TwinstarCode (deg onSet)
open TwinstarExtend (Fits Short)
variable {φ : Set n → Bool}
open TwinstarOracle (LinearCheck Active kernel)
open TwinstarKernel (Hole)
open TwinstarImage (project)
open TwinstarPairing (Price)
open TwinstarZone (Pays)
open SkylitBound (loss)
open SkylitRegion (mass)
open SkylitDark (debt)
open SkylitSum (through)
open TwinstarRankOne (Predicted)
theorem minimum (p : Paired L) (h : Critical X L)
    (e : 2*localRank X W≤dim X+lost L X W) :
    2^n+loss L (off X W)≤2*debt L (off X W) := by
  have t := TwinstarMajority.patch p h W
  have a : 2*localRank X W+1≤dim X+1+lost L X W := by omega
  have b := Nat.mul_le_mul_left (2^n) a
  rw [Nat.mul_add,Nat.mul_one] at b
  omega

theorem avoid (p : Paired L) (h : Critical X L)
    (e : 2*localRank X W≤dim X+lost L X W) :
    ∃ w, Dark L w ∧ Incl (through w) (off X W) := by
  apply Classical.byContradiction
  intro v
  have t : Safe L (off X W) :=
    fun w z d => v ⟨w,d,(SkylitSum.inside _ _).mp z⟩
  have a := minimum p h e
  rw [SkylitDark.debtZero t,Nat.mul_zero] at a
  have b : 0<2^n := Nat.pow_pos (by decide)
  omega

end Ternary.TwinstarBlocker
