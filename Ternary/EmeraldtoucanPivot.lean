import Ternary.EmeraldtoucanTips

/-! A triangle edge with a leaf endpoint requires a cross-polygon pivot. -/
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
theorem off_tri (g : Three L x F a b c) (k : Edge L F a r) :
    Outside a b c r := by
  obtain ⟨i,_,j⟩ := g.apart _ _ k
  exact ⟨Ne.symm (g.rest.graph.ne k),fun m => i (.inl ⟨rfl,m⟩),
    fun n => j (.inr ⟨rfl,n⟩)⟩

theorem single_price (g : Three L x F a b c) (f : Four L x F a r s t)
    (j : s≠b) (w : 0<Greenlet.fee L x a b) :
    Pivot L x a b r ∨ Pivot L x a b t := by
  have i := off_tri g f.rs
  have v := off_tri g (g.rest.graph.rev f.ur)
  have no := absent f g.diff.1.symm (Ne.symm i.2.1) (Ne.symm j) (Ne.symm v.2.1)
  obtain ⟨p,h,k⟩ := single g w no
  have b1 : ¬Mark b p x := by
    intro m
    have d := off_tri g k
    rcases g.only b p ⟨g.bc.1,k.2.1,m⟩ with u|u|u|u
    · unfold Is at u;unfold Outside at d;grind
    · unfold Is at u;unfold Outside at d;grind
    · unfold Is at u;unfold Outside at d;grind
    exact no p u
  have l := pivot g.rest.graph.cover g.rest.graph.hole h b1
  rcases neighbour g.rest f k with rfl|rfl
  · exact .inl l
  exact .inr l

end Ternary.Emeraldtoucan
