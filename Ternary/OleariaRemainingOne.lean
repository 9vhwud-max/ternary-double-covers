import Ternary.OleariaRemainingNone

/-! Every unit cell has at most one outgoing charge. -/
namespace Ternary.OleariaRemaining
open Cycle Lift
set_option maxHeartbeats 21380000
set_option maxRecDepth 21386

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
open OleariaFull
open OleariaTrigger
open OleariaShift
open OleariaLimit
open OleariaExtend
open OleariaSkip
open OleariaUnique
theorem at_most_one (h : Roof u a X P R) (s : S.Sublist P) (e : a*bill X S=u) :
    waiting X S R≤1 := by
  induction R with
  | nil => exact Nat.zero_le _
  | cons p R ih =>
    rw [first_unused]
    rcases bit X S p with v | v
    · rw [v,Nat.zero_add]
      exact ih (leave h)
    · have z := none_held (R:=R) (fun q t => exclusive h s e v t)
      rw [v,z]
      exact Nat.le_refl _

end Ternary.OleariaRemaining
