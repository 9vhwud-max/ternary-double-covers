import Ternary.OleariaMeasureLight

/-! Record the estimate directly for Boolean positive intersections. -/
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
theorem actual (w : 0<u)
    (h : ∀ S, S.Sublist P → bill X S≤u ∨ bill X S=2*u)
    (l : ∀ S, S.Sublist P → bill X S=2*u → k≤S.length) :
    (k+1)*total X P+(k+2)*(u*layer 0 1 X P)≤(k+2)*(2^P.length*u) := by
  apply simple w
  · intro S e
    rw [Nat.one_mul]
    exact h S e
  · intro S e
    rw [Nat.one_mul]
    exact l S e

end Ternary.OleariaMeasure
