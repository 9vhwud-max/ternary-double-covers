import Ternary.RosybillSum

/-! Keep track of an erased edge and its two trail endpoints. -/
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
structure Take (L : List (Box d)) (x : Window d) (F H : Matrix d)
    (a b : Box d) : Prop where
  graph : Graph L x F
  edge : Edge L F a b
  eq : H=drop F a b

structure Closed (L : List (Box d)) (x : Window d) (F : Matrix d) (n : Nat) : Prop where
  graph : Graph L x F
  size : duos L F=n
  even : ∀ t∈L, total L (F t)%2=0

structure Trail (L : List (Box d)) (x : Window d) (F : Matrix d)
    (n : Nat) (a b : Box d) : Prop where
  graph : Graph L x F
  size : duos L F=n
  left : a∈L
  right : b∈L
  even : ∀ t∈L, (total L (F t)+flag t a+flag t b)%2=0

theorem Take.ne (t : Take L x F H a b) : a≠b := t.graph.ne t.edge

theorem Take.mark (t : Take L x F H a b) : Mark a b x := t.graph.mark t.edge

theorem Take.earlier (t : Take L x F H a b) (w : Edge L H s u) : Edge L F s u :=
  (show Edge L (drop F a b) s u from t.eq ▸ w).old.1

theorem Take.fresh (t : Take L x F H a b) (w : Edge L H s u) : ¬ Is a b s u :=
  (show Edge L (drop F a b) s u from t.eq ▸ w).old.2

theorem Take.later (t : Take L x F H a b) (w : Edge L F s u)
    (v : ¬Is a b s u) : Edge L H s u := by rw [t.eq];exact w.later v

theorem Take.split (t : Take L x F H a b) (w : Edge L F s u) :
    Is a b s u ∨ Edge L H s u := by
  by_cases e : Is a b s u
  · exact .inl e
  exact .inr (t.later w e)

theorem Take.toll (t : Take L x F H a b) (f : Matrix d) (r : ∀ s u, f s u=f u s) :
    Rosybill.sum L F f=f a b+Rosybill.sum L H f := by
  rw [t.eq]
  exact t.graph.erase_sum t.edge f r

end Ternary.Paintedfinch
