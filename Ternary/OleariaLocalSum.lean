import Ternary.OleariaLocalPoint

/-! The occupied mass plus a reserve is paid by the upper count. -/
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
def total (X : List α) (P : List (α → Bool)) := face P (bill X)

theorem sum (w : 0<u) (h : Jump u a X P) :
    a*total X P + u*layer 0 a X P ≤ 2^P.length*u + u*layer (2*u) a X P := by
  have f := OleariaFace.compare (P:=P)
    (f:=fun S => a*bill X S+u*site 0 a X S)
    (g:=fun S => u+u*site (2*u) a X S)
    (fun S t => point w h t)
  rw [OleariaCube.add,OleariaCube.add,OleariaCube.pay,OleariaCube.pay,OleariaCube.pay,constant] at f
  exact f

end Ternary.OleariaLocal
