import Ternary.GroveForestMerge

/-! The two estimates for extending a stack by one symbol. -/
namespace Ternary.GroveInsert
open Cycle Lift
set_option maxHeartbeats 9480000
set_option maxRecDepth 9486

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
open GroveRoot (left right tagL tagR)
variable {s : R.Key → Nat} {f : P.Key → Nat} {g : Q.Key → Nat}
open GroveLabels (Shift Match column)
variable {L : List (Slice R P)} {D : List R.Key}
  {T : List (R.Key × Slice R Q)} {X : List Q.Key}
open GroveRead (Stack Level view)
variable {i z : R.Key} {Y : List P.Key}
open GroveLive (old)
open GroveEcho (layer)
theorem vacancies {p q x y : Nat} (a : q≤2^r*x) (b : p≤2*y) :
    q*p≤2^(r+1)*(x*y) := by
  apply Nat.le_trans (Nat.mul_le_mul a b)
  rw [Nat.pow_succ]
  exact Nat.le_of_eq (by ac_rfl)

theorem rows {p q l t : Nat} (a : n*r*q≤m*t) (b : n*p≤m*l) :
    n*(r+1)*(q*p)≤m*(t*p+q*l) := by
  rw [Nat.mul_add n r,Nat.mul_one,Nat.add_mul,Nat.mul_add m]
  apply Nat.add_le_add
  · rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ a
  rw [Nat.mul_left_comm n q, Nat.mul_left_comm m q]
  exact Nat.mul_le_mul_left _ b

end Ternary.GroveInsert
