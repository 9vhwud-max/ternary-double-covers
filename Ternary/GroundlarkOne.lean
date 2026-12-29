import Ternary.GroundlarkLetters

/-! At least two uncharged edges when the polygons share exactly one vertex. -/
namespace Ternary.Groundlark
open Lower Chart
set_option maxHeartbeats 4130000
set_option maxRecDepth 4136

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem can_rev (v : Can a b) : Can b a :=
  let ⟨y,e⟩ := v
  ⟨y,mark_rev e⟩

theorem no_price (g : Three L x F a b c) (q : Four L x F a r s t)
    (e : s≠b) (l : Can a s) (p : Can r t) : Greenlet.fee L x a b=0 := by
  apply Nat.eq_zero_of_not_pos
  intro u
  rcases single_price g q e u with j|j
  · exact impossible g q e j l p
  exact impossible g (q.swap g.rest) e j l (can_rev p)

theorem one_join (g : Three L x F a b c) (q : Four L x F a r s t)
    (e : s≠b) (f : s≠c) : Greenlet.due L x≤10 := by
  have v := g.rest.graph
  have i := off_tri g q.rs
  have j := off_tri g (v.rev q.ur)
  have l : Outside a b c s := ⟨Ne.symm q.rt,e,f⟩
  have z : Greenlet.fee L x b c=0 :=
    zero g.turn
      (absent q (Ne.symm g.diff.1) (Ne.symm i.2.1) (Ne.symm e) (Ne.symm j.2.1))
      (absent q g.diff.2.2 (Ne.symm i.2.2) (Ne.symm f) (Ne.symm j.2.2))
  have := g.pay
  have := q.pay
  have := Greenlet.cap L x a b
  have := Greenlet.cap L x c a
  have := Greenlet.cap L x a r
  have := Greenlet.cap L x r s
  have := Greenlet.cap L x s t
  have := Greenlet.cap L x t a
  by_cases w : 0<Greenlet.fee L x r s
  · obtain ⟨rt,sa⟩ := diagonals g q.turn i l w
    have := no_price g q e (can_rev sa) rt
    omega
  omega

end Ternary.Groundlark
