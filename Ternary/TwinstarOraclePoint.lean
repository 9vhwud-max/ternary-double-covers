import Ternary.TwinstarOracleCheck

/-! A positive bit has a nonzero witness somewhere. -/
namespace Ternary.TwinstarOracle
open Cycle Lift
set_option maxHeartbeats 12070000
set_option maxRecDepth 12076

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
theorem origin (e : LinearCheck φ) (a : Even F) (t : φ F=true) :
    ∃ x, F x=true := by
  apply Classical.byContradiction
  intro v
  have u : (fun x => F x ^^ F x)=F := by
    funext x
    cases j : F x with
    | true => exact False.elim (v ⟨x,j⟩)
    | false => rfl
  have b := e F F a a
  rw [u,t] at b
  contradiction

theorem weaken (p : Free (onSet (kernel φ) X) A) : Free (Supported X) A :=
  TwinstarField.enlarge (fun _ h => (restricted.mp h).1) p

end Ternary.TwinstarOracle
