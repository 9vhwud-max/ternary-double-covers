import Ternary.OleariaSharePins

/-! Pay for every delayed upper entry from incoming pins. -/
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
theorem cost (v : 0<a) (h : Jump u a X P) (l : Delayed u a k X P) :
    k*layer (2*u) a X P≤face P (receive u a X) := by
  rw [layer,←OleariaCube.pay]
  exact OleariaFace.compare (fun S e => receive_rate v h l e)

end Ternary.OleariaLayer
