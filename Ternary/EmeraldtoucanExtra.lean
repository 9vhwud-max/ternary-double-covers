import Ternary.FiretailSwap

/-! A charged triangle edge needs a further link on the square. -/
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
theorem extra (g : Three L x F a b c) (w : Hint L x a b p) :
    p=c ∨ Edge L F a p ∨ Edge L F b p := by
  have v := safe g.rest.graph.cover g.rest.graph.hole a b p w
  obtain ⟨_,_,_,i,j,m,_,l,r,_⟩ := w
  obtain ⟨e,f,h⟩ := g.diff
  rcases v.2 with z|z
  · rcases g.only a p ⟨i,m,z⟩ with u|u|u|u
    · unfold Is at u;grind
    · unfold Is at u;grind
    · unfold Is at u;grind
    exact .inr (.inl u)
  rcases g.only b p ⟨j,m,z⟩ with u|u|u|u
  · unfold Is at u;grind
  · unfold Is at u;grind
  · unfold Is at u;grind
  exact .inr (.inr u)

theorem other (g : Three L x F a b c) (v : 0<Greenlet.fee L x a b) :
    ∃ p, Hint L x a b p ∧ (Edge L F a p ∨ Edge L F b p) := by
  obtain ⟨p,q,i,j,n⟩ := Cootbill.conflict g.rest.graph.cover g.rest.graph.hole v
  rcases extra g i with t|t
  · exact ⟨q,j,(extra g j).resolve_left (fun k => n (t.trans k.symm))⟩
  exact ⟨p,i,t⟩

theorem single (g : Three L x F a b c) (v : 0<Greenlet.fee L x a b)
    (w : ∀ p, ¬Edge L F b p) : ∃ p, Hint L x a b p ∧ Edge L F a p :=
  let ⟨p,i,j⟩ := other g v
  ⟨p,i,j.resolve_right (w p)⟩

theorem zero (g : Three L x F a b c)
    (v : ∀ p, ¬Edge L F a p) (w : ∀ p, ¬Edge L F b p) : Greenlet.fee L x a b=0 := by
  apply Nat.eq_zero_of_not_pos
  intro t
  obtain ⟨p,_,u⟩ := single g t w
  exact v p u

end Ternary.Emeraldtoucan
