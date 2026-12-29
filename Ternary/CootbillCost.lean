import Ternary.CootbillCentre

/-! Discount all seven edges if fewer than two can be waived. -/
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
theorem half (k : Tour L x a b c r s t u) (h : CometCore.Twice L)
    (v : Seven L x) (n : ¬Tri L x) (e : 10<Greenlet.due L x) :
    Greenlet.fee L x a b≤1 := by
  apply Greenlet.half (safe h v.1 a b)
  constructor
  · refine two_only h k.ab.1 k.bc.1 ?_ (fun _ z => k.location h v n z)
    intro p z t
    obtain ⟨_,_,_,_,_,l,_⟩ := z
    exact n ⟨a,b,p,t.1,t.2.2,mark_rev t.2.1,k.ab.1,k.bc.1,l⟩
  intro p t
  rcases k.location h v n t with rfl|rfl
  · exact reflect (rotate (stops k.turn.turn.turn.turn.turn.turn h v n e))
  exact stops k h v n e

theorem cycle_cost (h : CometCore.Twice L) (v : Seven L x) (n : ¬Tri L x) :
    Greenlet.due L x≤10 := by
  obtain ⟨a,b,c,r,s,t,u,k⟩ := Marshwren.cycle h v n
  apply Nat.le_of_not_gt
  intro e
  have := k.pay
  have := half k h v n e
  have := half k.turn h v n e
  have := half k.turn.turn h v n e
  have := half k.turn.turn.turn h v n e
  have := half k.turn.turn.turn.turn h v n e
  have := half k.turn.turn.turn.turn.turn h v n e
  have := half k.turn.turn.turn.turn.turn.turn h v n e
  omega

end Ternary.Cootbill
