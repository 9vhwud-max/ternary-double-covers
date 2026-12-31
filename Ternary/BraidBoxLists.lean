import Ternary.BraidLineBranch

/-! Matching the physical input and output lists for the active case. -/
namespace Ternary.BraidBox
open Cycle Lift
set_option maxHeartbeats 9620000
set_option maxRecDepth 9626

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
theorem inputs (E : Entry P) (p : Seat P) (U : List (Seat P))
    (y : Q.Key) (V : Entry Q) :
    (branch E p U y V).extra.map (tensor P Q).box=
      prod (E.extra.map P.box) [Q.box y]++prod (p.zone.map P.box) (V.extra.map Q.box) := by
  change (rect E.extra [y]++rect p.zone V.extra).map
    (fun z => glue (P.box z.1) (Q.box z.2))=_
  rw [List.map_append,ForkBoard.chart,ForkBoard.chart]
  rfl

theorem concat (L M : List (Box t)) (N : List (Box r)) :
    prod (L++M) N=prod L N++prod M N := by
  simp [prod,rect,List.flatMap_append]

theorem outputs (E : Entry P) (p : Seat P) (U : List (Seat P))
    (y : Q.Key) (V : Entry Q) :
    body (branch E p U y V)=
      prod (boxes U++E.stop) [Q.box y]++prod [p.live] (body V) := by
  change @List.append (Box (Q.d+P.d)) (boxes (pair U [atKey Q y]))
    (prod E.stop [Q.box y]++prod [p.live] (body V))=_
  rw [concat,ForkSeat.amount,List.append_assoc]
  rfl

end Ternary.BraidBox
