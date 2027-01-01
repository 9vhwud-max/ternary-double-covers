import Ternary.HemlockLiftShift

/-! Appending the contracted point to a triangular list. -/
namespace Ternary.HemlockLift
open Cycle Lift
set_option maxHeartbeats 12810000
set_option maxRecDepth 12816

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
theorem back (h : Free (reduceAt V x) A) (a : ∃ F, V F ∧ F x=true) :
    Free V (A++[x]) := by
  induction A with
  | nil =>
    obtain ⟨F,f,t⟩ := a
    exact ⟨⟨F,f,t,by simp [Null]⟩,True.intro⟩
  | cons y A ih =>
    obtain ⟨⟨F,⟨f,p⟩,t,q⟩,u⟩ := h
    refine ⟨⟨F,f,t,?_⟩,ih u⟩
    intro z b
    rcases List.mem_append.mp b with m|m
    · exact q z m
    rwa [List.mem_singleton.mp m]

theorem exchange (X : Set n) (x : Pt n) (A : List (Pt n)) :
    off X (scope (A++[x])) = off (off X (site x)) (scope A) := by
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [TwinstarMissing.mem,TwinstarMissing.mem,TwinstarMissing.mem]
  have z : scope (A++[x]) y = (scope A y || site x y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [IbisCases.mem,List.mem_append,List.mem_singleton,
      Bool.or_eq_true,IbisCases.atSite]
  rw [z]
  cases scope A y <;> cases site x y <;> simp

end Ternary.HemlockLift
