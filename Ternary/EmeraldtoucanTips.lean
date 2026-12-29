import Ternary.EmeraldtoucanExtra

/-! A charged square edge away from the triangle needs both physical diagonals. -/
namespace Ternary.Emeraldtoucan
open Lower Chart
set_option maxHeartbeats 4120000
set_option maxRecDepth 4126

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem neighbour (q : Closed L x F 4) (f : Four L x F r s t u)
    (w : Edge L F r p) : p=s ∨ p=u := by
  have i := f.diff q
  have k := f.only r p w
  unfold Is at k
  grind

theorem absent (f : Four L x F r s t u) (v : a≠r) (w : a≠s) (k : a≠t) (l : a≠u)
    (p : Box d) : ¬Edge L F a p := by
  intro i
  have m := f.only a p i
  unfold Is at m
  grind

theorem plain (g : Three L x F a b c) (u : r≠a) (v : r≠b) (w : r≠c)
    (i : Edge L (lit x) r s) : Edge L F r s := by
  have t := g.only r s i
  unfold Is at t
  grind

def Outside (a b c r : Box d) := r≠a ∧ r≠b ∧ r≠c

theorem tips (g : Three L x F a b c) (f : Four L x F r s t u)
    (i : Outside a b c r) (j : Outside a b c s) (w : Hint L x r s p) :
    p=u ∨ p=t := by
  have k := safe g.rest.graph.cover g.rest.graph.hole r s p w
  obtain ⟨_,_,_,m,n,l,_,q,h,_⟩ := w
  rcases k.2 with z|z
  · have e := plain g i.1 i.2.1 i.2.2 ⟨m,l,z⟩
    exact .inl ((neighbour g.rest f e).resolve_left (Ne.symm h))
  have e := plain g j.1 j.2.1 j.2.2 ⟨n,l,z⟩
  exact .inr ((neighbour g.rest f.turn e).resolve_right (Ne.symm q))

theorem diagonals (g : Three L x F a b c) (f : Four L x F r s t u)
    (i : Outside a b c r) (j : Outside a b c s) (w : 0<Greenlet.fee L x r s) :
    Can r t ∧ Can s u := by
  obtain ⟨p,q,m,n,e⟩ := Cootbill.conflict g.rest.graph.cover g.rest.graph.hole w
  have z := tips g f i j m
  have y := tips g f i j n
  have d : Hint L x r s u ∧ Hint L x r s t := by grind
  exact ⟨d.2.reach,d.1.rev.reach⟩

end Ternary.Emeraldtoucan
