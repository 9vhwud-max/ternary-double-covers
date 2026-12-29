import Ternary.CootbillConflict

/-! Cost above ten would give two stops to every consecutive triangle. -/
namespace Ternary.Cootbill
open Lower Chart
set_option maxHeartbeats 4100000
set_option maxRecDepth 4106

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem centre (k : Tour L x a b c r s t u) (h : CometCore.Twice L)
    (v : Seven L x) (n : ¬Tri L x) (e : 10<Greenlet.due L x) :
    Pivot L x a b u := by
  by_cases i : 0<Greenlet.fee L x a b
  · exact (pair k h v n i).1
  have j : 0<Greenlet.fee L x u a := by
    have := k.pay
    have := Greenlet.cap L x b c
    have := Greenlet.cap L x c r
    have := Greenlet.cap L x r s
    have := Greenlet.cap L x s t
    have := Greenlet.cap L x t u
    omega
  exact (pair k.turn.turn.turn.turn.turn.turn h v n j).2

theorem stops (k : Tour L x a b c r s t u) (h : CometCore.Twice L)
    (v : Seven L x) (n : ¬Tri L x) (e : 10<Greenlet.due L x) :
    DoubleStop a b c := by
  obtain ⟨ab,ac,ar,_,at',au⟩ := k.distinct h v n
  obtain ⟨bc,_,_,bt,bu,_⟩ := k.turn.distinct h v n
  obtain ⟨_,_,ct,cu,_,_⟩ := k.turn.turn.distinct h v n
  have i := centre k h v n e
  have j := centre k.turn.turn h v n e
  have l := centre k.turn h v n e
  exact Chukar.two h i (j.flip h) k.bc.2.2 (mark_rev k.ab.2.2)
    (reach (l.flip h)) (mark_rev k.tu.2.2) k.tu.1 k.ab.1 k.cr.1
    ab ac bc au bu cu ar at' bt ct

end Ternary.Cootbill
