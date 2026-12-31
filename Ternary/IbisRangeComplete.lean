import Ternary.IbisThreeCombined

/-! A full symmetric difference forces the other two layers to span. -/
namespace Ternary.IbisRange
open Cycle Lift
set_option maxHeartbeats 10840000
set_option maxRecDepth 10846

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
theorem forced (h : trace P=full n)
    (u : rank (part P 0)<2^n) (v : rank (part P 1)<2^n) (t : rank (part P 2)<2^n) :
    rank (cup (part P 1) (part P 2))=2^n ∧
    rank (cup (part P 0) (part P 2))=2^n ∧
    rank (cup (part P 0) (part P 1))=2^n := by
  have e (x : Pt n) :
      part P 0 x=true ∨ part P 1 x=true ∨ part P 2 x=true :=
    (show ∀ a b c : Bool, (a ^^ b ^^ c)=true → a=true ∨ b=true ∨ c=true
      by decide) _ _ _ (congrFun h x)
  refine ⟨IbisOrder.cover ?_ u,IbisOrder.cover ?_ v,IbisOrder.cover ?_ t⟩ <;>
    intro x <;> rw [IbisOrder.test] <;> have := e x <;> grind

end Ternary.IbisRange
