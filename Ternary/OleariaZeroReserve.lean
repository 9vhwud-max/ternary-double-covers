import Ternary.OleariaTopPopulation

/-! Keep the entire zero layer when bounding the top frequency. -/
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
theorem reserve (w : 0<u) (v : 0<a) (h : Jump u a X P) (l : Delayed u a k X P) :
    layer 0 a X P+(k+1)*layer (2*u) a X P≤2^P.length := by
  have e := frequency w v h l
  have t := population w a X P
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Ternary.OleariaZero
