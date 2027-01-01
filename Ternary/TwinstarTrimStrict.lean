import Ternary.TwinstarTrimAdjust

/-! One strict drop from each nonzero question. -/
namespace Ternary.TwinstarTrim
open Cycle Lift
set_option maxHeartbeats 12080000
set_option maxRecDepth 12086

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
theorem strict (e : LinearCheck φ) (v : Active φ X) : deg (kernel φ) X<dim X := by
  obtain ⟨A,p,_,a⟩ := TwinstarCode.exactSize (kernel φ) X
  obtain ⟨F,s,t,b⟩ := cancel e v p
  obtain ⟨x,r⟩ := TwinstarOracle.origin e s.1 t
  have u : Free (Supported X) (x::A) :=
    ⟨⟨F,s,r,b⟩,TwinstarOracle.weaken p⟩
  have q := IbisFour.upper u
  rw [List.length_cons,a] at q
  exact q

end Ternary.TwinstarTrim
