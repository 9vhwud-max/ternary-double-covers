import Ternary.OleariaTrackLedger

/-! Moving the first position to the two branches preserves their combined charge. -/
namespace Ternary.OleariaTrack
open Cycle Lift
set_option maxHeartbeats 21440000
set_option maxRecDepth 21446

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace
open OleariaCube
open OleariaOut
open OleariaIn
open OleariaCross
theorem split (u a : Nat) (X : List α) (p : α → Bool) (R S : List (α → Bool)) :
    ledger u a X R S+ledger u a X R (p::S) =
    ledger u a X (p::R) S+ledger u (2*a) (X.filter p) R S := by
  unfold ledger
  rw [receive_more,edge,send_more,route]
  omega

end Ternary.OleariaTrack
