import Ternary.EmeraldtoucanPivot

/-! The disjoint configuration and rotation at a chosen common vertex. -/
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
theorem disjoint (g : Three L x F a b c) (q : Four L x F r s t u)
    (i : ∀ p, ¬Edge L F a p) (j : ∀ p, ¬Edge L F b p)
    (k : ∀ p, ¬Edge L F c p) : Greenlet.due L x≤8 := by
  rw [g.pay,q.pay,zero g i j,zero g.turn j k,zero g.turn.turn k i]
  have := Greenlet.cap L x r s
  have := Greenlet.cap L x s t
  have := Greenlet.cap L x t u
  have := Greenlet.cap L x u r
  omega

theorem start_at (q : Four L x F r s t u) (e : Edge L F a p) :
    ∃ j k l, Four L x F a j k l := by
  have v := q.only _ _ e
  have k : a=r ∨ a=s ∨ a=t ∨ a=u := by unfold Is at v;grind
  rcases k with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,q⟩
  · exact ⟨_,_,_,q.turn⟩
  · exact ⟨_,_,_,q.turn.turn⟩
  exact ⟨_,_,_,q.turn.turn.turn⟩

end Ternary.Emeraldtoucan
