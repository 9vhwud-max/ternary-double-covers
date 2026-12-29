import Ternary.TitmouseLeaf

/-! Both edges to the isolated leaf are free. -/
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
theorem spare (g : Three L x F a b c) (q : Four L x F a r b t)
    (l : ¬Can t c) (u : ¬Can t r) : Greenlet.fee L x a t=0 := by
  have v := g.rest.graph
  have h := safe v.cover v.hole a t
  apply Greenlet.waived h
  have z (p) (e : Hint L x a t p) : p=b := by
    have d := h _ e
    have i := off_tri g (v.rev q.ur)
    have y := e.rev.reach
    have pc : p≠c := fun f => l (f ▸ y)
    have pr : p≠r := fun f => u (f ▸ y)
    obtain ⟨_,_,_,m,n,o,_,pa,pt,_⟩ := e
    rcases d.2 with d|d
    · rcases g.only a p ⟨m,o,d⟩ with r1|r1|r1|r1
      · unfold Is at r1;grind
      · unfold Is at r1;grind
      · unfold Is at r1;grind
      have := neighbour g.rest q r1
      grind
    have w := plain g i.1 i.2.1 i.2.2 ⟨n,o,d⟩
    exact (neighbour g.rest q.turn.turn.turn w).resolve_left (Ne.symm pa)
  rintro ⟨p,q,i,j,w⟩
  exact w ((z p i).trans (z q j).symm)

theorem trade (g : Three L x F a b c) (q : Four L x F a r b t)
    (v : Pivot L x a c r) : Greenlet.due L x≤10 := by
  obtain ⟨i,j⟩ := apart g q v
  have m := spare g q i j
  have n := spare g.swap.turn.turn (q.swap g.rest).turn.turn i j
  have := Greenlet.cap L x a b
  have := Greenlet.cap L x b c
  have := Greenlet.cap L x c a
  have := Greenlet.cap L x a r
  have := Greenlet.cap L x r b
  rw [g.pay,q.pay,Greenlet.symmetric L x t a,m,n]
  omega

end Ternary.Titmouse
