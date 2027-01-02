import Ternary.OleariaBalanceRule

/-! The scale-free delayed moment inequality. -/
namespace Ternary.OleariaBalance
open Cycle Lift
set_option maxHeartbeats 21530000
set_option maxRecDepth 21536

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
theorem simple (w : 0<u) (h : Jump u 1 X P) (l : Delayed u 1 k X P) :
    (k+1)*total X P+(k+2)*(u*layer 0 1 X P)≤(k+2)*(2^P.length*u) := by
  simpa only [Nat.one_mul] using balance w (by decide : 0<1) h l

end Ternary.OleariaBalance
