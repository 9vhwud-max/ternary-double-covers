import Ternary.NerineBudgetHalves

/-! Request integer normalized counts on every selection. -/
namespace Ternary.NerineSift
open Cycle Lift
set_option maxHeartbeats 20880000
set_option maxRecDepth 20886

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
def Integral (X : List α) (P : List (α → Bool)) :=
  ∀ Q, Q.Sublist P → X.length ∣ bill X Q

theorem sub (h : Integral X P) (s : Q.Sublist P) : Integral X Q :=
  fun _ g => h _ (g.trans s)

end Ternary.NerineSift
