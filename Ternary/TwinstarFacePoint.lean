import Ternary.TwinstarMergeEquivalent

/-! One reading on a nonempty line-even support already suffices. -/
namespace Ternary.TwinstarFace
open Cycle Lift
set_option maxHeartbeats 12150000
set_option maxRecDepth 12156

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
theorem reference (u : Even F) (q : F x=true) : Free (onSet Even F) [x] :=
  ⟨⟨F,⟨u,IbisTilt.refl _⟩,q,by intro _ a; cases a⟩,True.intro⟩

theorem unique (u : Even F) (q : F x=true) : Total (onSet Even F) [x] := by
  rintro G ⟨p,h⟩ a y
  cases j : G y with
  | false => rfl
  | true =>
    have b : Even (fun z => F z ^^ G z) := TraceCode.linear n u p
    have c : (F x ^^ G x)=true := by rw [q,a x (by simp)]; rfl
    obtain ⟨z,k,m⟩ := TraceMeet.intersect b p c j
    change (F z ^^ G z)=true at k
    rw [h z m,m] at k
    contradiction

end Ternary.TwinstarFace
