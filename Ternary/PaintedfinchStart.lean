import Ternary.PaintedfinchTake

/-! Find and erase the first edge of an even graph. -/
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
theorem first (h : CometCore.Twice L) (v : count L x=0) (e : duos L (lit x)=n) :
    Closed L x (lit x) n :=
  ⟨initial h v,e,fun t _ => Sandgrouse.row_even h t x⟩

theorem Closed.find (q : Closed L x F (n+1)) : ∃ a b, Edge L F a b := by
  have v : duos L F≠0 := by rw [q.size];omega
  have find (A : List (Box d)) (h : duos A F≠0) : ∃ a b, Edge A F a b := by
    induction A with
    | nil => exact False.elim (h rfl)
    | cons a A ih =>
      rw [duos] at h
      by_cases z : total A (F a)=0
      · obtain ⟨u,v,i,j,k⟩ := ih (by omega)
        exact ⟨u,v,List.mem_cons_of_mem _ i,List.mem_cons_of_mem _ j,k⟩
      obtain ⟨u,i,t⟩ := witness z
      have := q.graph.bit a u
      exact ⟨a,u,List.mem_cons_self ..,List.mem_cons_of_mem _ i,by omega⟩
  exact find L v

theorem Closed.start (q : Closed L x F (n+1)) (v : Edge L F a b) :
    ∃ H, Take L x F H a b ∧ Trail L x H n a b := by
  have g := q.graph
  have := g.erase_size v
  have := q.size
  refine ⟨drop F a b,⟨g,v,rfl⟩,g.erase a b,by omega,v.1,v.2.1,?_⟩
  intro t i
  rw [← g.erase_row v t]
  exact q.even t i

theorem Closed.begin_walk (q : Closed L x F (n+1)) :
    ∃ a b H, Take L x F H a b ∧ Trail L x H n a b :=
  let ⟨a,b,t⟩ := q.find
  ⟨a,b,q.start t⟩

end Ternary.Paintedfinch
