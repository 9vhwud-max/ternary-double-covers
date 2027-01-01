import Ternary.TwinstarRegionMeasure

/-! Supermodularity of every shortened binary dimension. -/
namespace Ternary.TwinstarRegion
open Cycle Lift
set_option maxHeartbeats 12030000
set_option maxRecDepth 12036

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
theorem join (u : Within (off X Y) A) (p : Free (onSet V X) A)
    (q : Free (onSet V Y) B) : Free (onSet V (cup X Y)) (B++A) := by
  induction B with
  | nil => exact TwinstarField.enlarge (fun _ e => TwinstarCode.mono (IbisTilt.left _ _) e) p
  | cons y B ih =>
    obtain ⟨⟨F,h,m,t⟩,s⟩ := q
    refine ⟨⟨F,TwinstarCode.mono (IbisTilt.right _ _) h,m,TraceLone.append t ?_⟩,ih s⟩
    intro x a
    exact TwinstarField.vanish h (TwinstarMissing.mem.mp (u x a)).2

theorem super (v : Linear V) (X Y : Set n) :
    deg V X+deg V Y≤deg V (cap X Y)+deg V (cup X Y) := by
  obtain ⟨A,u,p,t⟩ := outside V X Y
  obtain ⟨B,f,_,b⟩ := TwinstarCode.exactSize V Y
  have r := charge v t
  have k := TwinstarField.upper v (join u p f)
  rw [List.length_append,b] at k
  omega

end Ternary.TwinstarRegion
