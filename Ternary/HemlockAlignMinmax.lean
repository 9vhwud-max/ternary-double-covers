import Ternary.HemlockAlignBalance

/-! Simultaneous tightness of both optimizations. -/
namespace Ternary.HemlockAlign
open Cycle Lift
set_option maxHeartbeats 12930000
set_option maxRecDepth 12936

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
open HemlockPair (silent)
theorem minmax (u : Linear U) (v : Linear V) (X : Set n) :
    ∃ A Y, Common U V X A ∧ Incl Y X ∧
      deg U X = A.length + deg (silent U V A) X ∧
      deg U Y = rate V Y + deg (silent U V A) X ∧
      (∀ B, Common U V X B → B.length ≤ A.length) ∧
      (∀ B, deg (silent U V A) X ≤ deg (silent U V B) X) := by
  obtain ⟨A,Y,f,r,t⟩ := HemlockBounds.optimum (U:=U) (V:=V) u v X
  have z := counts u v f
  refine ⟨A,Y,f,r,by omega,by omega,?_,?_⟩
  · intro B b
    have h := HemlockBounds.weak u v b r
    omega
  intro B
  have h := ceiling (U:=U) (V:=V) u v r B
  omega

end Ternary.HemlockAlign
