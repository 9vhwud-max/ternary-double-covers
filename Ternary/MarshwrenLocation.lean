import Ternary.MarshwrenCircuit

/-! Distinctness and the two possible triangle tips at a seven-cycle edge. -/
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
theorem Tour.three (k : Tour L x a b c r s t u) (n : ¬Tri L x) : a≠r := by
  intro e
  subst r
  exact n ⟨a,b,c,k.ab.2.2,k.bc.2.2,k.cr.2.2,k.ab.1,k.bc.1,k.cr.1⟩

theorem Tour.distinct (k : Tour L x a b c r s t u) (h : CometCore.Twice L)
    (v : Seven L x) (n : ¬Tri L x) :
    a≠b ∧ a≠c ∧ a≠r ∧ a≠s ∧ a≠t ∧ a≠u :=
  let g := initial h v.1
  ⟨g.ne k.ab,k.skips.1,k.three n,Ne.symm (k.turn.turn.turn.turn.three n),
    Ne.symm k.skips.2.2.2.2.2.1,Ne.symm (g.ne k.ua)⟩

theorem Tour.neighbours (k : Tour L x a b c r s t u) (h : CometCore.Twice L)
    (v : Seven L x) (n : ¬Tri L x)
    (i : p∈L) (m : Mark a p x) : p=b ∨ p=u := by
  obtain ⟨ab,ac,ar,ax,at',au⟩ := k.distinct h v n
  have t := k.only a p ⟨k.ab.1,i,m⟩
  unfold Is at t
  grind

theorem Tour.location (k : Tour L x a b c r s t u) (h : CometCore.Twice L)
    (v : Seven L x) (n : ¬Tri L x)
    (w : Hint L x a b p) : p=u ∨ p=c := by
  have e := safe h v.1 a b p w
  obtain ⟨_,_,_,_,_,i,_,j,l,_⟩ := w
  rcases e.2 with m|m
  · exact .inl ((k.neighbours h v n i m).resolve_left (Ne.symm l))
  exact .inr ((k.turn.neighbours h v n i m).resolve_right (Ne.symm j))

end Ternary.Marshwren
