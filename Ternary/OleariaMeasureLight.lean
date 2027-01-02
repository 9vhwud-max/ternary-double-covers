import Ternary.OleariaBalanceSimple

/-! The bound requires no alignment when every cell is below one unit. -/
namespace Ternary.OleariaMeasure
open Cycle Lift
set_option maxHeartbeats 21540000
set_option maxRecDepth 21546

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace OleariaCube OleariaOut OleariaIn
open OleariaShare
open OleariaLayer
open OleariaTop
open OleariaZero
open OleariaLocal
open OleariaLedger
open OleariaBalance
theorem light (h : ∀ S, S.Sublist P → bill X S≤u) (w : 0<u) :
    Jump u 1 X P ∧ Delayed u 1 k X P := by
  constructor
  · exact fun S e => Or.inl (by rw [Nat.one_mul];exact h S e)
  intro S e t
  rw [Nat.one_mul] at t
  have g := h S e
  omega

end Ternary.OleariaMeasure
