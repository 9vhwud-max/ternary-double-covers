import Ternary.HemlockScaleList

/-! Adding one actual occurrence adds a single scalar check. -/
namespace Ternary.HemlockScale
open Cycle Lift
set_option maxHeartbeats 12950000
set_option maxRecDepth 12956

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
open TracePoint (point)
open IbisBound (sig)
open IbisSlice (add)
open IbisWhole (shade)
open IbisPoint (price)
open IbisSum (keep meets)
open TernShift (Paired)
variable {L M R : List (Box n)} {b g : Box n}
open HemlockKern (code load)
theorem addBox (U : Set n → Prop) (L : List (Box n)) (A : List (Pt n)) (b : Box n) :
    silent U (code (b::L)) A =
      HemlockLinear.check (silent U (code L) A) (fun F => dot A F (sig b)) := by
  funext F
  apply propext
  rw [iffTest,HemlockLinear.check,iffTest]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨⟨h,fun _ e => t _ (List.mem_cons_of_mem _ e)⟩,t _ (by simp)⟩
  rintro ⟨⟨h,t⟩,p⟩
  refine ⟨h,?_⟩
  intro z e
  rcases List.mem_cons.mp e with rfl|l
  · exact p
  exact t z l

theorem unaffected (U : Set n → Prop) (A : List (Pt n)) :
    silent U (code []) A = U := by
  funext F
  exact propext ⟨fun t => t.1,fun t => iffTest.mpr ⟨t,by intro _ e; cases e⟩⟩

end Ternary.HemlockScale
