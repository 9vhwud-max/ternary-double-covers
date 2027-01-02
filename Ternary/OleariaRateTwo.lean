import Ternary.OleariaRateSingleton

/-! Nonconstant tests exclude a doubling before two positions. -/
namespace Ternary.OleariaRate
open Cycle Lift
set_option maxHeartbeats 21560000
set_option maxRecDepth 21566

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
open OleariaMeasure
open OleariaEmpty
theorem two (w : 0<u) (e : X.length≤u)
    (b : ∀ p∈P, ∃ x∈X, p x=false) : Delayed u 1 2 X P := by
  intro S s f
  rw [Nat.one_mul] at f
  cases S with
  | nil => rw [zero] at f;omega
  | cons p S =>
    cases S with
    | nil =>
      have t := single e (b p (List.singleton_sublist.mp s))
      omega
    | cons q S => simp

end Ternary.OleariaRate
