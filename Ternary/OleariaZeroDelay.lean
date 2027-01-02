import Ternary.OleariaZeroReserve

/-! The first moment bounds the upper population even without explicit delays. -/
namespace Ternary.OleariaZero
open Cycle Lift
set_option maxHeartbeats 21500000
set_option maxRecDepth 21506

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
theorem initial (h : a*X.length≤u) (w : 0<u) : Delayed u a 1 X P := by
  intro S _ e
  cases S with
  | nil => rw [zero] at e;omega
  | cons p S => simp

end Ternary.OleariaZero
