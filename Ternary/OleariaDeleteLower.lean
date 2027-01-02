import Ternary.OleariaMinimalTop

/-! Filtering the first position does not change the surviving tail count. -/
namespace Ternary.OleariaDelete
open Cycle Lift
set_option maxHeartbeats 21300000
set_option maxRecDepth 21306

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
theorem unchanged (v : 0<a) (h : Peak u a X (p::P)) :
    (keep X P).filter p=keep X P := by
  apply (show ((keep X P).filter p).Sublist (keep X P) from List.filter_sublist).eq_of_length
  apply Nat.le_antisymm (List.length_filter_le _ _)
  have c : 0<a*2^P.length := Nat.mul_pos v (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ c
  have t := h.1
  have b := tail_bill h
  rw [scale,Nat.mul_assoc] at t
  unfold bill at t b
  rw [commute] at t
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end Ternary.OleariaDelete
