import Ternary.BraidPlyExpand

/-! Actual families with exponential mean live count. -/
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
def tree (B : Portal k F A) : Nat → Family
  | 0 => BraidPly.zero
  | h+1 => expand (BraidPly.init B) (tree B h) k

theorem exhausted (B : Portal k F A) (Y : Family) :
    ∀ z, ((expand (BraidPly.init B) Y k).rows z).slots.length≤0 := by
  have u := BraidPly.bound (BraidPly.init B) Y (k:=k) B.bound k
  rw [Nat.sub_self] at u
  exact u

theorem mean (B : Portal k F A) (h : Nat) : Mean (A^h) (tree B h).rows := by
  induction h with
  | zero => exact BraidLocal.unit _
  | succ h ih =>
    rw [Nat.pow_succ]
    exact BraidLocal.finish (BraidPly.credit (BraidPly.init B) (tree B h)
      (BraidLocal.start B _) ih k) (exhausted B (tree B h))

end Ternary.BraidHold
