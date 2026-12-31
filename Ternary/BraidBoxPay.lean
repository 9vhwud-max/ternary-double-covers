import Ternary.BraidBoxLists

/-! The trade is preserved in both cases of the attachment. -/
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
theorem active (e : Sound x E) (v : Sound y V) (h : E.slots=p::U) :
    Trade ((tensor P Q).box (x,y))
      ((branch E p U y V).extra.map (tensor P Q).box) (body (branch E p U y V)) := by
  have a := e.trade
  rw [body,h,ForkSeat.one,List.cons_append] at a
  rw [outputs,inputs]
  exact BraidRoom.graft a v.trade p.cut

theorem passive (e : Sound x E) (h : E.slots=[]) (Q : Floor) (y : Q.Key) :
    Trade ((tensor P Q).box (x,y))
      ((fixed Q E y).extra.map (tensor P Q).box) (body (fixed Q E y)) := by
  have a := e.trade
  rw [body,h] at a
  have i : (fixed Q E y).extra.map (tensor P Q).box=
      prod (E.extra.map P.box) [Q.box y] := BraidLine.keyList P Q E.extra [y]
  rw [i]
  exact ForkChart.right a (Q.box y)

theorem pay (e : Sound x E) (v : Sound y V) :
    Trade ((tensor P Q).box (x,y))
      ((attach E y V).extra.map (tensor P Q).box) (body (attach E y V)) := by
  cases j : E.slots with
  | nil => rw [BraidLine.quiet j]; exact passive e j Q y
  | cons p U => rw [BraidLine.work j]; exact active e v j

end Ternary.BraidBox
