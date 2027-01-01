import Ternary.HemlockOracleSave

/-! Equality of the localized kernels after both reductions. -/
namespace Ternary.HemlockTrial
open Cycle Lift
set_option maxHeartbeats 12970000
set_option maxRecDepth 12976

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
open HemlockScale (Check)
theorem keepEq (U : Set n → Prop) (L : List (Box n)) (A : List (Pt n)) (X : Set n) :
    onSet (silent U (code (keep L X)) A) X = onSet (silent U (code L) A) X := by
  funext F
  apply propext
  simp only [onSet,HemlockScale.iffTest]
  constructor
  · rintro ⟨⟨p,u⟩,t⟩
    exact ⟨⟨p,(HemlockOracle.filtered (U:=U) ⟨p,t⟩ A L).mp u⟩,t⟩
  rintro ⟨⟨p,u⟩,t⟩
  exact ⟨⟨p,(HemlockOracle.filtered (U:=U) ⟨p,t⟩ A L).mpr u⟩,t⟩

theorem dropEq (U : Set n → Prop) (A : List (Pt n))
    (s : ∀ z, X z=true → shade (b::L) z=false) :
    onSet (silent U (code L) A) X = onSet (silent U (code (b::L)) A) X := by
  funext F
  apply propext
  simp only [onSet,HemlockScale.iffTest]
  constructor
  · rintro ⟨⟨p,u⟩,t⟩
    exact ⟨⟨p,HemlockOracle.skip s t u⟩,t⟩
  rintro ⟨⟨p,u⟩,t⟩
  exact ⟨⟨p,fun _ j => u _ (List.mem_cons_of_mem _ j)⟩,t⟩

end Ternary.HemlockTrial
