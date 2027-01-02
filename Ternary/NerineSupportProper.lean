import Ternary.NerineUniformRealized

/-! A minimal failure still balances each strict sublist. -/
namespace Ternary.NerineSupport
open Cycle Lift
set_option maxHeartbeats 20940000
set_option maxRecDepth 20946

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
def Strict (X : List α) (P : List (α → Bool)) :=
  ∀ R, R.Sublist P → R.length<P.length → bill X R=X.length

theorem of_fair (h : Fair X P) : Strict X P :=
  fun S e _ => h S e

end Ternary.NerineSupport
