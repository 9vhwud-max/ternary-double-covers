import Ternary.NerineSplitBoth

/-! Request one answer for each test. -/
namespace Ternary.NerinePaths
open Cycle Lift
set_option maxHeartbeats 20920000
set_option maxRecDepth 20926

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
abbrev Answers (α : Type) := (α → Bool) → Bool

def fibre (X : List α) (P : List (α → Bool)) (s : Answers α) :=
  keep X (P.map (fun p => selectBit p (s p)))

theorem branch (X : List α) (p : α → Bool) (P : List (α → Bool)) (s : Answers α) :
    fibre X (p::P) s = fibre (X.filter (selectBit p (s p))) P s := rfl

end Ternary.NerinePaths
