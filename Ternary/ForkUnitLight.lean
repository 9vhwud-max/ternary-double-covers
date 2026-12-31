import Ternary.ForkPartsIteration

/-! Selecting many low weight seats without assuming they have different live boxes. -/
namespace Ternary.ForkUnit
open Cycle Lift
set_option maxHeartbeats 9370000
set_option maxRecDepth 9376

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
open ForkTrail (weight)

open ForkLetters (Clears Good Modular)
open ForkStocks (Stage Stock)
def small (R : Nat) (U : List (Seat P)) :=
  U.filter fun p => decide (p.zone.length≤R)

theorem bound (R : Nat) (U : List (Seat P)) :
    (R+1)*(U.length-(small R U).length)≤weight U := by
  induction U with
  | nil => simp [ForkTrail.zero]
  | cons p U ih =>
    rw [ForkTrail.step]
    by_cases h : p.zone.length≤R
    · have e : small R (p::U)=p::small R U := by simp [small,h]
      rw [e,List.length_cons,List.length_cons,Nat.succ_sub_succ]
      omega
    have e : small R (p::U)=small R U := by simp [small,h]
    have s : (small R U).length≤U.length := List.length_filter_le _ _
    rw [e,List.length_cons]
    have j : U.length+1-(small R U).length=1+(U.length-(small R U).length) := by omega
    rw [j,Nat.mul_add,Nat.mul_one]
    omega

theorem enough {R k : Nat} {U : List (Seat P)} (h : 2*k≤U.length)
    (l : 2*weight U≤(R+1)*U.length) : k≤(small R U).length := by
  have q := bound R U
  apply Nat.le_of_not_lt
  intro bad
  have m : U.length < 2*(U.length-(small R U).length) := by omega
  have j := Nat.mul_lt_mul_of_pos_left m (show 0<R+1 by omega)
  rw [Nat.mul_left_comm (R+1) 2] at j
  omega

end Ternary.ForkUnit
