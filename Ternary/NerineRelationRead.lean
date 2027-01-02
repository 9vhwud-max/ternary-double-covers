import Ternary.NerineBiasPass

/-! The extreme answer is one parity equation on the actual rows. -/
namespace Ternary.NerineRelation
open Cycle Lift
set_option maxHeartbeats 21000000
set_option maxRecDepth 21006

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
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
open NerineExtreme
open NerineParity
open NerineBias
theorem read {b : Bool} (h : Strict X P) (g : Extreme X P b)
    (v : z∈X) : code P z=b := by
  induction P generalizing X b with
  | nil =>
    have e : 0 < X.length := List.length_pos_of_mem v
    unfold Extreme at g
    rw [zero] at g
    cases b
    · change X.length=0 at g
      omega
    · rfl
  | cons p P ih =>
    by_cases u : P=[]
    · subst P
      exact single g v
    rw [more]
    cases a : p z
    · obtain ⟨r,t⟩ := pass (strict_flip h) u (opposite h g)
      rw [ih r t (List.mem_filter.mpr ⟨v,by simp [a]⟩)]
      cases b <;> rfl
    · obtain ⟨r,t⟩ := pass h u g
      rw [ih r t (List.mem_filter.mpr ⟨v,a⟩)]
      cases b <;> rfl

end Ternary.NerineRelation
