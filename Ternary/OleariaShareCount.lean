import Ternary.OleariaFluxBound

/-! Sum the indicator of one specified layer. -/
namespace Ternary.OleariaShare
open Cycle Lift
set_option maxHeartbeats 21470000
set_option maxRecDepth 21476

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace OleariaCube OleariaOut OleariaIn

def layer (u a : Nat) (X : List α) (P : List (α → Bool)) :=
  face P (site u a X)

theorem sub_jump (h : Jump u a X P) (e : S.Sublist P) : Jump u a X S :=
  fun _ t => h _ (t.trans e)

theorem sub_delay (h : Delayed u a k X P) (e : S.Sublist P) : Delayed u a k X S :=
  fun _ t => h _ (t.trans e)

end Ternary.OleariaShare
