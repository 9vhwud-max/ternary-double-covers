import Ternary.OleariaLedgerMerge

/-! A bound for arbitrary sample size and scale with a doubled layer. -/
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
theorem balance (w : 0<u) (v : 0<a) (h : Jump u a X P)
    (l : Delayed u a k X P) :
    (k+1)*(a*total X P)+(k+2)*(u*layer 0 a X P)≤(k+2)*(2^P.length*u) :=
  merge (OleariaLocal.sum w h) (scale_reserve (reserve w v h l) u)

end Ternary.OleariaBalance
