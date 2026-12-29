import Ternary.TitmouseSpare

/-! Bound all seven charges for three triangles sharing an edge. -/
namespace Ternary.Titmouse
open Lower Chart
set_option maxHeartbeats 4140000
set_option maxRecDepth 4146

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem limit (g : Three L x F a b c) (q : Four L x F a r b t)
    (v : 0<Greenlet.fee L x a c) : Greenlet.due L x≤10 := by
  rcases single_price g.swap q g.diff.2.1 v with p|p
  · exact trade g q p
  exact trade g (q.swap g.rest) p

theorem double_join (g : Three L x F a b c) (q : Four L x F a r b t) :
    Greenlet.due L x≤10 := by
  by_cases v : 0<Greenlet.fee L x a c
  · exact limit g q v
  by_cases w : 0<Greenlet.fee L x b c
  · exact limit g.swap.turn.turn q.turn.turn w
  have := Greenlet.cap L x a b
  have := Greenlet.cap L x a r
  have := Greenlet.cap L x r b
  have := Greenlet.cap L x b t
  have := Greenlet.cap L x t a
  rw [g.pay,q.pay,Greenlet.symmetric L x c a]
  omega

end Ternary.Titmouse
