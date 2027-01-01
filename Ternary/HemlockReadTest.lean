import Ternary.HemlockReadProduct

/-! Dual testing on triangular lists. -/
namespace Ternary.HemlockRead
open Cycle Lift
set_option maxHeartbeats 12890000
set_option maxRecDepth 12896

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
theorem apart (A : List (Pt n)) (h : ∀ x, F x=true → G x=false) :
    dot A F G=false := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    cases e : F x with
    | false => simp [dot,e,ih]
    | true => simp [dot,e,h _ e,ih]

theorem null (p : Null A F) (G : Set n) : dot A F G=false := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    have e : Null A F := fun y h => p y (List.mem_cons_of_mem _ h)
    simp [dot,p x (by simp),ih e]

theorem free (p : Free V A) (h : ∀ G, V G → dot A F G=false) : Null A F := by
  induction A with
  | nil => intro _ k; cases k
  | cons x A ih =>
    obtain ⟨⟨G,g,e,t⟩,s⟩ := p
    have q := h _ g
    rw [dot,e,swap A,null t] at q
    have a : F x=false := by simpa using q
    intro y j
    rcases List.mem_cons.mp j with r|r
    · rw [r,a]
    apply ih s _ y r
    intro H k
    simpa [dot,a] using h _ k

end Ternary.HemlockRead
