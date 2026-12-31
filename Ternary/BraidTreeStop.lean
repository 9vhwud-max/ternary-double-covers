import Ternary.BraidFieldLocate

/-! Counting the terminal outputs in active and idle rows. -/
namespace Ternary.BraidTree
open Cycle Lift
set_option maxHeartbeats 9650000
set_option maxRecDepth 9656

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
def gain (E : Entry P) := (body E).length

theorem gain_eq (E : Entry P) : gain E=E.slots.length+E.stop.length :=
  GrovePath.length E

theorem positive (u : Sound x E) : 0<gain E := by
  rw [gain_eq]; exact u.positive

theorem idle (h : E.slots=[]) (y : Q.Key) (V : Entry Q) :
    (attach E y V).stop.length=E.stop.length := by
  rw [BraidLine.quiet h]
  exact (ForkBoard.size E.stop [Q.box y]).trans (Nat.mul_one _)

theorem paying (h : E.slots=p::U) (y : Q.Key) (V : Entry Q) :
    (attach E y V).stop.length=E.stop.length+gain V := by
  rw [BraidLine.work h]
  change (prod E.stop [Q.box y]++prod [p.live] (body V)).length=_
  rw [List.length_append,ForkBoard.size,ForkBoard.size,List.length_singleton,
    List.length_singleton,Nat.mul_one,Nat.one_mul]
  rfl

end Ternary.BraidTree
