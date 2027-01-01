import Ternary.TernTestBooks

/-! Even and odd receipts constrain the same supported dimension. -/
namespace Ternary.TernDrift
open Cycle Lift
set_option maxHeartbeats 11560000
set_option maxRecDepth 11566

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
open TernTest (pairs)
theorem twice (p : Paired L) (u : Visible L X) :
    2*dim X≤L.length := by
  have a := IbisStrict.total X
  have b := TernTest.parity p u
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^n from Nat.pow_pos (by decide))
  rw [Nat.mul_add] at b
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]
  omega

theorem bounds (p : Paired L) (u : Visible L X) (v : Live X) :
    2*dim X+2≤L.length+pairs L ∧ 2*dim X+pairs L≤L.length+2 := by
  have a := IbisStrict.even v
  have b := IbisStrict.odd X
  have c := TernTest.parity p u
  rw [Nat.mul_add,Nat.mul_one] at a
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (show 0<2^n from Nat.pow_pos (by decide)) <;>
    simp only [Nat.mul_add,Nat.mul_two,Nat.mul_left_comm (2^n) 2] at * <;> omega

end Ternary.TernDrift
