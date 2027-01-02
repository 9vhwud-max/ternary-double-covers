import Ternary.NerineSiftInherit

/-! Ask only for all-positive marginal equalities. -/
namespace Ternary.NerineBalance
open Cycle Lift
set_option maxHeartbeats 20890000
set_option maxRecDepth 20896

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
def Fair (X : List α) (P : List (α → Bool)) :=
  ∀ Q, Q.Sublist P → bill X Q=X.length

theorem empty (X : List α) : Fair X [] := by
  intro S hs
  have v := hs.length_le
  have e := hs.eq_of_length (Nat.le_antisymm v (Nat.zero_le _))
  rw [e,zero]

theorem drop (h : Fair X P) (s : Q.Sublist P) : Fair X Q :=
  fun _ g => h _ (g.trans s)

end Ternary.NerineBalance
