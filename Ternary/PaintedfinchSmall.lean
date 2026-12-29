import Ternary.PaintedfinchExtend

/-! Even remainders with up to three edges. -/
namespace Ternary.Paintedfinch
open Lower Chart
set_option maxHeartbeats 4080000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem Take.skip (v : Take L x F H a b) (w : Take L x H K b c) : a≠c :=
  fun e => v.fresh w.edge (.inr ⟨rfl,e.symm⟩)

theorem Closed.empty (v : Closed L x F 0) : ¬Edge L F a b :=
  fun t => by have := v.graph.pos t;have := v.size;omega

theorem Closed.not_one (v : Closed L x F 1) : False := by
  obtain ⟨_,_,_,t,q⟩ := v.begin_walk
  exact t.ne q.zero

theorem Closed.not_two (v : Closed L x F 2) : False := by
  obtain ⟨_,_,_,t,q⟩ := v.begin_walk
  obtain ⟨_,r,_⟩ := q.last t.ne
  exact t.skip r rfl

theorem Closed.triangle (v : Closed L x F 3) :
    ∃ a b c, Mark a b x ∧ Mark b c x ∧ Mark c a x ∧ a∈L ∧ b∈L ∧ c∈L := by
  obtain ⟨a,b,_,t,q⟩ := v.begin_walk
  obtain ⟨c,_,r,w⟩ := q.extend t.ne
  obtain ⟨_,s,_⟩ := w.last (t.skip r)
  exact ⟨a,b,c,t.mark,r.mark,s.mark,t.edge.1,r.edge.1,s.edge.1⟩

end Ternary.Paintedfinch
