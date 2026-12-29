import Ternary.TitmouseDouble

/-! Every seven-window has a half-unit price at most ten. -/
namespace Ternary.Flowerpiercer
open Lower Chart
set_option maxHeartbeats 4150000
set_option maxRecDepth 4156

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem at_vertex (g : Three L x F a b c) (q : Four L x F a r s t) :
    Greenlet.due L x≤10 := by
  by_cases e : s=b
  · subst s
    exact Titmouse.double_join g q
  by_cases f : s=c
  · subst s
    exact Titmouse.double_join g.swap q
  exact Groundlark.one_join g q e f

theorem at_edge (g : Three L x F a b c) (q : Four L x F r s t u) (e : Edge L F a p) :
    Greenlet.due L x≤10 := by
  obtain ⟨_,_,_,j⟩ := start_at q e
  exact at_vertex g j

theorem tri_price (h : CometCore.Twice L) (v : Seven L x) (e : Tri L x) :
    Greenlet.due L x≤10 := by
  obtain ⟨a,b,c,F,g⟩ := Firetail.peel h v e
  obtain ⟨r,s,t,u,q⟩ := Firetail.square g.rest
  by_cases m : ∃ p, Edge L F a p
  · obtain ⟨_,j⟩ := m
    exact at_edge g q j
  by_cases n : ∃ p, Edge L F b p
  · obtain ⟨_,j⟩ := n
    exact at_edge g.turn q j
  by_cases i : ∃ p, Edge L F c p
  · obtain ⟨_,j⟩ := i
    exact at_edge g.turn.turn q j
  have := Emeraldtoucan.disjoint g q (fun p t => m ⟨p,t⟩)
    (fun p t => n ⟨p,t⟩) (fun p t => i ⟨p,t⟩)
  omega

theorem seven (h : CometCore.Twice L) (v : Seven L x) : Greenlet.due L x≤10 := by
  by_cases i : Tri L x
  · exact tri_price h v i
  exact Cootbill.cycle_cost h v i

end Ternary.Flowerpiercer
