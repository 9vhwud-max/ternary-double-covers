import Ternary.FiretailPeel

/-! Recognize the four remaining edges and rotate both polygons. -/
namespace Ternary.Firetail
open Lower Chart
set_option maxHeartbeats 4110000
set_option maxRecDepth 4116

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem square (q : Closed L x F 4) : ∃ r s t u, Four L x F r s t u := by
  obtain ⟨r,s,_,j₁,v₁⟩ := q.begin_walk
  obtain ⟨t,_,j₂,v₂⟩ := v₁.extend j₁.ne
  obtain ⟨u,_,j₃,v₃⟩ := v₂.extend (j₁.skip j₂)
  have ru : r≠u := by rintro rfl;exact v₃.finish.not_one
  obtain ⟨_,j₄,v₄⟩ := v₃.last ru
  refine ⟨r,s,t,u,j₁.edge,j₁.earlier j₂.edge,j₁.earlier (j₂.earlier j₃.edge),
    j₁.earlier (j₂.earlier (j₃.earlier j₄.edge)),j₁.skip j₂,j₂.skip j₃,?_,?_⟩
  · intro l k e
    exact (j₁.split e).imp_right fun p => (j₂.split p).imp_right fun q =>
      (j₃.split q).imp_right fun v => (j₄.split v).resolve_right v₄.empty
  rw [j₁.pay,j₂.pay,j₃.pay,j₄.pay,v₄.free]
  omega

theorem Three.turn (g : Three L x F a b c) : Three L x F b c a := by
  refine ⟨g.bc,g.ca,g.ab,g.rest,?_,?_,?_⟩
  · intro i j m
    have := g.apart i j m
    exact ⟨this.2.1,this.2.2,this.1⟩
  · intro i j m
    have := g.only i j m
    grind
  have := g.pay
  omega

theorem Four.turn (g : Four L x F r s t u) : Four L x F s t u r := by
  refine ⟨g.st,g.tu,g.ur,g.rs,g.su,Ne.symm g.rt,?_,?_⟩
  · intro i j m
    have := g.only i j m
    grind
  have := g.pay
  omega

end Ternary.Firetail
