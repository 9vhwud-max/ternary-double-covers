import Ternary.BraidBoxPay

/-! The stationary and moving reserves meet no common key. -/
namespace Ternary.BraidRoll
open Cycle Lift
set_option maxHeartbeats 9630000
set_option maxRecDepth 9636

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
theorem branchDistinct (e : Sound x E) (v : Sound y V) (p : Seat P)
    (U : List (Seat P)) : ((x,y)::(branch E p U y V).extra).Nodup := by
  have d := List.nodup_cons.mp v.distinct
  rw [BraidLine.reserve]
  apply Maskedowl.seam (ForkCells.distinct e.distinct (by simp))
    (ForkCells.distinct p.distinct d.2)
  rintro ⟨a,b⟩ i j
  have k := List.mem_singleton.mp (ForkCells.member.mp i).2
  exact d.1 (k ▸ (ForkCells.member.mp j).2)

theorem distinct (e : Sound x E) (v : Sound y V) :
    ((x,y)::(attach E y V).extra).Nodup := by
  cases j : E.slots with
  | nil =>
    rw [BraidLine.quiet j,BraidLine.full]
    exact ForkCells.distinct e.distinct (by simp)
  | cons p U => rw [BraidLine.work j]; exact branchDistinct e v p U

end Ternary.BraidRoll
