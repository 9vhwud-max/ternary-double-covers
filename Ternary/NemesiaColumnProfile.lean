import Ternary.Chart
import Ternary.Lift

/-! Test the three trits of one parameter at a column. -/
namespace Ternary.NemesiaColumn
open Cycle Lift
set_option maxHeartbeats 20430000
set_option maxRecDepth 20436

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}

abbrev Col (α : Type) := Fin 3 → α → Bool

def arity (q : Col α) (z : α) :=
  (q 0 z).toNat + (q 1 z).toNat + (q 2 z).toNat

def Proper (Q : List (Col α)) (X : List α) :=
  ∀ z ∈ X, ∀ q ∈ Q, arity q z=1 ∨ arity q z=2

def Alive (Q : List (Col α)) (X : List α) :=
  ∀ z ∈ X, ∀ q ∈ Q, 0<arity q z

theorem live {Q : List (Col α)} (h : Proper Q X) : Alive Q X := by
  intro z hz q hq
  have e := h z hz q hq
  omega

end Ternary.NemesiaColumn
