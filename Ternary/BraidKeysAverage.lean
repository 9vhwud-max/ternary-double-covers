import Ternary.BraidKeysValue

/-! Attaching a fresh independent child never decreases the mean credit. -/
namespace Ternary.BraidKeys
open Cycle Lift
set_option maxHeartbeats 9680000
set_option maxRecDepth 9686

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
theorem row (a : Mean G D) (E : Entry P) :
    Q.keys.length*value G E≤sumAt (fun y => value G (attach E y (D y))) Q.keys := by
  cases h : E.slots with
  | nil =>
    rw [GroveReady.constant (k:=value G E) (fun y _ => idle h G y (D y)),Nat.mul_comm]
    exact Nat.le_refl _
  | cons p U =>
    rw [BraidBranch.shift (l:=fun y => gain (D y)) (fun y => active h G y (D y)),
      step h G,Nat.mul_comm,Nat.add_mul]
    exact Nat.add_le_add_left a _

theorem advance (a : Mean G D) (v : Credit G n C) :
    Credit G n (BraidTree.next C D) := by
  unfold Credit
  apply Nat.le_trans _ (BraidBranch.lower _ (fun x => value G (C x)) (fun x => row a (C x)))
  rw [GroveForest.cells,←Nat.mul_assoc,Nat.mul_comm _ Q.keys.length]
  exact Nat.mul_le_mul_left _ v

end Ternary.BraidKeys
