import Ternary.MarshwrenTour

/-! Triangle-free holes with seven marks close only at step seven. -/
namespace Ternary.Marshwren
open Lower Chart
set_option maxHeartbeats 4090000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem cycle (h : CometCore.Twice L) (v : Seven L x) (t0 : ¬Tri L x) :
    ∃ a b c r s t u, Tour L x a b c r s t u := by
  have g : Closed L x (lit x) 7 := Paintedfinch.first h v.1 v.2
  obtain ⟨a,b,F₁,m₁,w₁⟩ := g.begin_walk
  obtain ⟨c,F₂,m₂,w₂⟩ := w₁.extend m₁.ne
  obtain ⟨r,F₃,m₃,w₃⟩ := w₂.extend (m₁.skip m₂)
  have ar : a≠r := by
    intro z
    subst r
    exact t0 ⟨a,b,c,m₁.mark,m₂.mark,m₃.mark,m₁.edge.1,m₂.edge.1,m₃.edge.1⟩
  obtain ⟨s,F₄,m₄,w₄⟩ := w₃.extend ar
  obtain ⟨t,F₅,m₅,w₅⟩ := w₄.extend (triangle_free w₄ t0)
  have at' : a≠t := by
    rintro rfl
    exact w₅.finish.not_two
  obtain ⟨u,F₆,m₆,w₆⟩ := w₅.extend at'
  have au : a≠u := by
    rintro rfl
    exact w₆.finish.not_one
  obtain ⟨F₇,m₇,w₇⟩ := w₆.last au
  have ub : u≠b := by
    intro e
    have l := m₆.earlier m₇.edge
    have q := m₁.fresh (m₂.earlier (m₃.earlier (m₄.earlier (m₅.earlier l))))
    exact q (.inr ⟨e,rfl⟩)
  refine ⟨a,b,c,r,s,t,u,m₁.edge,⟨m₂.edge.1,m₂.edge.2.1,m₂.mark⟩,
    ⟨m₃.edge.1,m₃.edge.2.1,m₃.mark⟩,⟨m₄.edge.1,m₄.edge.2.1,m₄.mark⟩,
    ⟨m₅.edge.1,m₅.edge.2.1,m₅.mark⟩,⟨m₆.edge.1,m₆.edge.2.1,m₆.mark⟩,
    ⟨m₇.edge.1,m₇.edge.2.1,m₇.mark⟩,
    ⟨m₁.skip m₂,m₂.skip m₃,m₃.skip m₄,m₄.skip m₅,m₅.skip m₆,m₆.skip m₇,ub⟩,?_,?_⟩
  · intro l k e
    rcases m₁.split e with f|e
    · exact .inl f
    right
    rcases m₂.split e with f|e
    · exact .inl f
    right
    rcases m₃.split e with f|e
    · exact .inl f
    right
    rcases m₄.split e with f|e
    · exact .inl f
    right
    rcases m₅.split e with f|e
    · exact .inl f
    right
    rcases m₆.split e with f|e
    · exact .inl f
    exact .inr ((m₇.split e).resolve_right w₇.empty)
  rw [Paintedfinch.due h,m₁.pay,m₂.pay,m₃.pay,m₄.pay,m₅.pay,m₆.pay,m₇.pay,w₇.free]
  omega

end Ternary.Marshwren
