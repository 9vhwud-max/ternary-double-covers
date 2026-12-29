import Ternary.PaintedfinchSmall

/-! The actual half-price charge is the initial edge toll. -/
namespace Ternary.Paintedfinch
open Lower Chart
set_option maxHeartbeats 4080000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
noncomputable def toll (L : List (Box d)) (x : Window d) (F : Matrix d) : Nat :=
  Rosybill.sum L F (Greenlet.fee L x)

theorem Take.pay (t : Take L x F H a b) :
    Paintedfinch.toll L x F=Greenlet.fee L x a b+Paintedfinch.toll L x H :=
  t.toll (Greenlet.fee L x) (Greenlet.symmetric L x)

theorem Closed.free (q : Closed L x F 0) : Paintedfinch.toll L x F=0 :=
  q.graph.empty_sum q.size _

theorem due (h : CometCore.Twice L) (x : Window d) :
    Greenlet.due L x=Paintedfinch.toll L x (lit x) := by
  apply pairs_eq
  intro u i v j
  have t := Greenlet.dominated h i j x
  have := Berrypecker.bound_entry L x u v
  have := Treetop.bit x u v
  rcases (show lit x u v=0 ∨ lit x u v=1 by omega) with e|e
  · rw [e,Nat.zero_mul];omega
  rw [e,Nat.one_mul]

end Ternary.Paintedfinch
