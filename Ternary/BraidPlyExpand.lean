import Ternary.BraidPlyFamily

/-! A sequential product with a fixed family of children. -/
namespace Ternary.BraidPly
open Cycle Lift
set_option maxHeartbeats 9700000
set_option maxRecDepth 9706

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
def expand (X Y : Family) : Nat → Family
  | 0 => X
  | j+1 => more (expand X Y j) Y

theorem dimension (X Y : Family) (j : Nat) :
    (expand X Y j).board.d=X.board.d+j*Y.board.d := by
  induction j with
  | zero => simp [expand]
  | succ j ih => rw [expand,axes,ih,Nat.succ_mul]; omega

theorem credit (X Y : Family) (c : Credit G n X.rows) (a : Mean G Y.rows)
    (j : Nat) : Credit G n (expand X Y j).rows := by
  induction j with
  | zero => exact c
  | succ j ih => exact BraidKeys.advance a ih

theorem bound (X Y : Family) (u : ∀ x, (X.rows x).slots.length≤k) (j : Nat) :
    ∀ z, ((expand X Y j).rows z).slots.length≤k-j := by
  induction j with
  | zero => exact u
  | succ j ih =>
    intro z
    let L := expand X Y j
    change (attach (L.rows z.1) z.2 (Y.rows z.2)).slots.length≤_
    rw [BraidField.length]
    have s : (L.rows z.1).slots.length≤k-j := ih _
    omega

end Ternary.BraidPly
