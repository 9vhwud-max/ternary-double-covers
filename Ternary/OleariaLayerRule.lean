import Ternary.OleariaLayerCost

/-! Bound the frequency of the doubled layer by the ordinary layer. -/
namespace Ternary.OleariaLayer
open Cycle Lift
set_option maxHeartbeats 21480000
set_option maxRecDepth 21486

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
theorem frequency (w : 0<u) (v : 0<a) (h : Jump u a X P)
    (l : Delayed u a k X P) :
    k*layer (2*u) a X P≤layer u a X P := by
  apply Nat.le_trans (cost v h l)
  apply OleariaFlux.bound
  intro S e
  have z := h S e
  omega

end Ternary.OleariaLayer
