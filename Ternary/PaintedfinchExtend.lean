import Ternary.PaintedfinchStart

/-! A trail must continue until the two odd endpoints have met. -/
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
theorem Trail.finish (q : Trail L x F n a a) : Closed L x F n := by
  refine ⟨q.graph,q.size,?_⟩
  intro t i
  have := q.even t i
  omega

theorem Trail.find (q : Trail L x F n a b) (v : a≠b) : ∃ c, Edge L F b c := by
  have w := q.even b q.right
  simp [Rosybill.flag,Ne.symm v] at w
  obtain ⟨c,m,u⟩ := witness (show total L (F b)≠0 by omega)
  have := q.graph.bit b c
  exact ⟨c,q.right,m,by omega⟩

theorem Trail.next (q : Trail L x F (n+1) a b) (m : Edge L F b c) :
    ∃ H, Take L x F H b c ∧ Trail L x H n a c := by
  have g := q.graph
  have := g.erase_size m
  have := q.size
  refine ⟨drop F b c,⟨g,m,rfl⟩,g.erase b c,by omega,q.left,m.2.1,?_⟩
  intro t i
  have := q.even t i
  have := g.erase_row m t
  omega

theorem Trail.extend (q : Trail L x F (n+1) a b) (v : a≠b) :
    ∃ c H, Take L x F H b c ∧ Trail L x H n a c :=
  let ⟨c,m⟩ := q.find v
  ⟨c,q.next m⟩

theorem Trail.zero (q : Trail L x F 0 a b) : a=b := by
  apply Classical.byContradiction
  intro e
  obtain ⟨c,m⟩ := q.find e
  have := q.graph.pos m
  have := q.size
  omega

theorem Trail.last (q : Trail L x F 1 a b) (v : a≠b) :
    ∃ H, Take L x F H b a ∧ Closed L x H 0 := by
  obtain ⟨c,H,t,r⟩ := q.extend v
  obtain rfl := r.zero
  exact ⟨H,t,r.finish⟩

end Ternary.Paintedfinch
