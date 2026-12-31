import Ternary.BraidHoldTree

/-! Exact dimension recurrence and a geometric upper bound. -/
namespace Ternary.BraidHold
open Cycle Lift
set_option maxHeartbeats 9710000
set_option maxRecDepth 9716

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
open ForkRoutes (liftAt)
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
variable {α β : Type} {m n k r t F A : Nat} {P Q : Floor}
variable {x z : P.Key} {y w : Q.Key} {E : Entry P} {V : Entry Q}
  {p : Seat P} {U : List (Seat P)}
open BraidLine (fixed branch attach)
open BraidTree (gain)
variable {C : P.Key → Entry P} {D : Q.Key → Entry Q}
  {f : P.Key → Nat} {g : Q.Key → Nat} {G j : Nat}
open BraidSites (Small combine)
open BraidKeys (value Mean Credit)
open BraidPly (Family more expand)
theorem axes (B : Portal k F A) (h : Nat) :
    (tree B (h+1)).board.d=B.board.d+k*(tree B h).board.d :=
  BraidPly.dimension (BraidPly.init B) _ _

theorem width (B : Portal k F A) (p : 2≤k) (h : Nat) :
    (tree B h).board.d+B.board.d≤B.board.d*k^h := by
  induction h with
  | zero =>
    change 0+B.board.d≤_
    simp
  | succ h ih =>
    have j := Nat.mul_le_mul_left k ih
    rw [Nat.mul_add,Nat.mul_left_comm k B.board.d (k^h)] at j
    have t := Nat.mul_le_mul_right B.board.d p
    rw [axes,Nat.pow_succ,Nat.mul_comm (k^h)]
    omega

theorem family (B : Portal k F A) (p : 2≤k) (h : Nat) :
    ∃ X : Family, X.board.d+B.board.d≤B.board.d*k^h ∧ Mean (A^h) X.rows :=
  ⟨_,width B p h,mean B h⟩

end Ternary.BraidHold
