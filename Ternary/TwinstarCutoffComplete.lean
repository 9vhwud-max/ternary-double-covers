import Ternary.TwinstarTrimStrict

/-! Every point of a missing field can restore full observation. -/
namespace Ternary.TwinstarCutoff
open Cycle Lift
set_option maxHeartbeats 12090000
set_option maxRecDepth 12096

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
theorem complete (e : LinearCheck φ)
    (t : Total (onSet (kernel φ) X) A)
    (s : Supported X F) (q : φ F=true) (z : Null A F) (b : F x=true) :
    Total (Supported X) (x::A) := by
  intro G p a
  have y : Null A G := fun w j => a w (List.mem_cons_of_mem _ j)
  cases h : φ G with
  | false => exact t G (TwinstarOracle.restricted.mpr ⟨p,h⟩) y
  | true =>
    have r : onSet (kernel φ) X (fun w => F w ^^ G w) :=
      TwinstarOracle.restricted.mpr ⟨IbisSharp.linear X s p,by rw [e _ _ s.1 p.1,q,h]; rfl⟩
    have u := t _ r (fun w j => by simp [z w j,y w j]) x
    change (F x ^^ G x)=false at u
    rw [b,a x (by simp)] at u
    contradiction

theorem number (e : LinearCheck φ) (v : Active φ X) :
    deg (kernel φ) X+1=dim X := by
  obtain ⟨A,p,t,a⟩ := TwinstarCode.exactSize (kernel φ) X
  obtain ⟨F,s,q,z⟩ := TwinstarTrim.cancel e v p
  obtain ⟨x,b⟩ := TwinstarOracle.origin e s.1 q
  have f : Free (Supported X) (x::A) := ⟨⟨F,s,b,z⟩,TwinstarOracle.weaken p⟩
  obtain ⟨B,u,w,c⟩ := IbisFour.basis X
  have d := TraceField.same (IbisSharp.linear X) f (complete e t s q z b) u w
  rwa [List.length_cons,a,c] at d

end Ternary.TwinstarCutoff
