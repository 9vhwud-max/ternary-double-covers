import Ternary.OleariaMinimalScale

/-! A minimal top intersection has only small proper marginals. -/
namespace Ternary.OleariaMinimal
open Cycle Lift
set_option maxHeartbeats 21290000
set_option maxRecDepth 21296

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
def Peak (u a : Nat) (X : List α) (P : List (α → Bool)) :=
  a*bill X P=2*u ∧
  ∀ Q, Q.Sublist P → Q.length<P.length → a*bill X Q≤u

theorem tail_bill (h : Peak u a X (p::P)) : a*bill X P≤u :=
  h.2 P ((List.Sublist.refl _).cons _) (by simp)

end Ternary.OleariaMinimal
