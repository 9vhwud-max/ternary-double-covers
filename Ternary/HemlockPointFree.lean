import Ternary.HemlockRateSubmodular

/-! Completing independent measurements off a region. -/
namespace Ternary.HemlockPoint
open Cycle Lift
set_option maxHeartbeats 12790000
set_option maxRecDepth 12796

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
def Reads (V : Set n → Prop) (Y : Set n) (A : List (Pt n)) :=
  ∀ F, V F → Null A F → ∀ x, Y x=true → F x=false

theorem patch (b : Within X A) (p : Free V A)
    (q : Free (onSet V (comp X)) B) : Free V (B++A) := by
  induction B with
  | nil => exact p
  | cons x B ih =>
    obtain ⟨⟨F,u,t,h⟩,s⟩ := q
    refine ⟨⟨F,u.1,t,?_⟩,ih s⟩
    intro z r
    rcases List.mem_append.mp r with a|a
    · exact h z a
    exact TwinstarField.vanish u (by simp [comp,b z a])

theorem limited (v : Linear V) (b : Within X A) (p : Free V A) :
    A.length ≤ rate V X := by
  obtain ⟨B,q,_,e⟩ := TwinstarCode.exactSize V (comp X)
  have s := patch b p q
  rw [←HemlockRate.whole V] at s
  have u := TwinstarField.upper v s
  rw [List.length_append,e] at u
  have t := HemlockRate.account (V:=V) v X
  omega

end Ternary.HemlockPoint
