import Ternary.FiretailSquare

/-! Reverse either polygon, keeping prices and the common residual graph. -/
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
theorem is_flip (a b s t : Box d) : Is a b s t ↔ Is b a s t := by
  unfold Is
  grind

theorem Three.swap (g : Three L x F a b c) : Three L x F a c b := by
  have w := initial g.rest.graph.cover g.rest.graph.hole
  refine ⟨w.rev g.ca,w.rev g.bc,w.rev g.ab,g.rest,?_,?_,?_⟩
  · intro i j m
    rw [is_flip a c,is_flip c b,is_flip b a]
    have := g.apart i j m
    exact ⟨this.2.2,this.2.1,this.1⟩
  · intro i j m
    rw [is_flip a c,is_flip c b,is_flip b a]
    have := g.only i j m
    grind
  rw [g.pay,Greenlet.symmetric L x c a,Greenlet.symmetric L x b c,Greenlet.symmetric L x a b]
  omega

theorem Four.swap (z : Closed L x F 4) (g : Four L x F r s t u) :
    Four L x F r u t s := by
  have w := z.graph
  refine ⟨w.rev g.ur,w.rev g.tu,w.rev g.st,w.rev g.rs,g.rt,Ne.symm g.su,?_,?_⟩
  · intro i j m
    rw [is_flip r u,is_flip u t,is_flip t s,is_flip s r]
    have := g.only i j m
    grind
  rw [g.pay,Greenlet.symmetric L x r s,Greenlet.symmetric L x s t,
    Greenlet.symmetric L x t u,Greenlet.symmetric L x u r]
  omega

theorem Three.diff (g : Three L x F a b c) : a≠b ∧ b≠c ∧ c≠a :=
  let w := initial g.rest.graph.cover g.rest.graph.hole
  ⟨w.ne g.ab,w.ne g.bc,w.ne g.ca⟩

theorem Four.diff (w : Closed L x F 4) (g : Four L x F r s t u) :
    r≠s ∧ r≠t ∧ r≠u ∧ s≠t ∧ s≠u ∧ t≠u :=
  ⟨w.graph.ne g.rs,g.rt,Ne.symm (w.graph.ne g.ur),w.graph.ne g.st,g.su,w.graph.ne g.tu⟩

end Ternary.Firetail
