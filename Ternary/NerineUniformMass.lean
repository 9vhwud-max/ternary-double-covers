import Ternary.NerinePathsMembers

/-! Positive marginals give every joint answer the same multiplicity. -/
namespace Ternary.NerineUniform
open Cycle Lift
set_option maxHeartbeats 20930000
set_option maxRecDepth 20936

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
open NerinePaths
theorem mass (h : Fair X P) (s : Answers α) :
    2^P.length * (fibre X P s).length=X.length := by
  induction P generalizing X with
  | nil => simp [fibre,keep]
  | cons p P ih =>
    obtain ⟨a,b⟩ := both h (s p)
    rw [branch,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,ih b,a]

end Ternary.NerineUniform
