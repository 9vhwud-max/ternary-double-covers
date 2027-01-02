import Ternary.OleariaTrackStep

/-! An outgoing unit is all that can remain at a terminal cell. -/
namespace Ternary.OleariaSpend
open Cycle Lift
set_option maxHeartbeats 21450000
set_option maxRecDepth 21456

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
open OleariaTrack
theorem base_spend (h : Roof u a X [] R) :
    ledger u a X R []≤site u a X [] := by
  rw [bottom]
  unfold send site
  by_cases e : a*bill X []=u
  · rw [ite_eq_left e,Nat.one_mul]
    exact at_most_one h (.refl _) e
  simp [e]

end Ternary.OleariaSpend
