import Ternary.BraidKeysAverage

/-! The mean credit of the initial portal. -/
namespace Ternary.BraidLocal
open Cycle Lift
set_option maxHeartbeats 9690000
set_option maxRecDepth 9696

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
theorem start (B : Portal k F A) (G : Nat) : Credit G (G*A) B.rows := by
  unfold Credit
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left G B.mean)
  rw [←BraidBranch.scale]
  apply BraidBranch.mono
  intro x _
  exact Nat.le_add_left _ _

theorem empty (E : Entry P) (h : E.slots.length≤0) (G : Nat) :
    value G E=gain E := by
  rw [value,BraidTree.gain_eq,Nat.eq_zero_of_le_zero h,Nat.mul_zero,Nat.zero_add,
    Nat.add_zero]

end Ternary.BraidLocal
