import Ternary.IbisEqualMinimax

/-! A full rank supplement determines all supported functions. -/
namespace Ternary.IbisSharp
open Cycle Lift
set_option maxHeartbeats 11120000
set_option maxRecDepth 11126

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open IbisMasks (mask fee score)
open IbisCriterion (Gate Bad)
open IbisCases (site scope Picks)
theorem determine : rank (cup (comp X) (scope A))=2^n ↔ Total (Supported X) A := by
  let W := cup (comp X) (scope A)
  constructor
  · intro h F p z
    obtain ⟨B,_,t,l⟩ := IbisFour.basis (comp W)
    have e : B=[] := by
      unfold dim at l
      rw [IbisSlice.compComp] at l
      exact List.length_eq_zero_iff.mp (by change rank W=2^n at h; omega)
    rw [e] at t
    refine t F ⟨p.1,?_⟩ (by intro x v; contradiction)
    rw [IbisSlice.compComp]
    intro x a
    rcases IbisOrder.test.mp a with b|b
    · exact p.2 x b
    exact z x (IbisCases.mem.mp b)
  intro t
  apply Nat.le_antisymm (IbisPrice.cap _)
  apply Nat.le_of_not_lt
  intro u
  obtain ⟨F,v,q,x,j⟩ := IbisPrice.short u
  have p : Supported X F := ⟨v,fun y b => q y (IbisOrder.test.mpr (Or.inl b))⟩
  have e := t F p (fun y b => q y (IbisOrder.test.mpr (Or.inr (IbisCases.mem.mpr b)))) x
  rw [j] at e; contradiction

theorem linear (X : Set n) : TraceList.Linear (Supported X) := by
  intro F G p q
  exact ⟨TraceCode.linear n p.1 q.1,fun x e => by simp [p.2 x e,q.2 x e]⟩

end Ternary.IbisSharp
