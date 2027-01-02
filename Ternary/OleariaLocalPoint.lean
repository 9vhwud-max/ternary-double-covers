import Ternary.OleariaZeroDelay

/-! Charge one unit even at a missing entry. -/
namespace Ternary.OleariaLocal
open Cycle Lift
set_option maxHeartbeats 21510000
set_option maxRecDepth 21516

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
theorem point (w : 0<u) (h : Jump u a X P) (e : S.Sublist P) :
    a*bill X S+u*site 0 a X S≤u+u*site (2*u) a X S := by
  have t := h S e
  unfold site
  split <;> split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

end Ternary.OleariaLocal
