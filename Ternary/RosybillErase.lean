import Ternary.RosybillGraph

/-! Deleting an edge removes exactly one occurrence-pair contribution. -/
namespace Ternary.Rosybill
open Lower Chart
set_option maxHeartbeats 4070000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem is_rev (a b u v : Box d) : Is a b u v ↔ Is a b v u := by
  unfold Is
  grind

theorem drop_le (F : Matrix d) (a b u v : Box d) : drop F a b u v≤F u v := by
  unfold drop
  split <;> omega

theorem Graph.erase (g : Graph L x F) (a b : Box d) : Graph L x (drop F a b) := by
  refine ⟨g.cover,g.hole,?_,fun u v => Nat.le_trans (drop_le ..) (g.le u v)⟩
  intro u v
  unfold drop
  rw [g.sym u v]
  simp only [is_rev a b u v]

theorem clear_left (v : a≠s) (w : b≠s) (F : Matrix d) (t : Box d) :
    drop F a b s t=F s t := by simp [drop,Is,Ne.symm v,Ne.symm w]

theorem clear_right (v : a≠s) (w : b≠s) (F : Matrix d) (t : Box d) :
    drop F a b t s=F t s := by simp [drop,Is,Ne.symm v,Ne.symm w]

theorem unchanged (F : Matrix d) (z : a∉A) (w : b∉A) (t : Box d) :
    total A (drop F a b t)=total A (F t) := by
  apply sum_eq
  intro c u
  exact clear_right (a:=a) (b:=b) (s:=c) (fun k => z (k.symm ▸ u)) (fun k => w (k.symm ▸ u)) _ _

theorem Graph.erase_size (g : Graph L x F) (m : Edge L F a b) :
    duos L F=1+duos L (drop F a b) := by
  obtain ⟨A,q⟩ := front m.1 m.2.1 (g.ne m)
  obtain ⟨u,v⟩ := g.unique m q
  have t : duos A (drop F a b)=duos A F := by
    apply pairs_eq
    intro s n t _
    exact clear_left (a:=a) (b:=b) (s:=s) (fun k => u (k.symm ▸ n)) (fun k => v (k.symm ▸ n)) _ _
  have l : drop F a b a b=0 := by simp [drop,Is]
  rw [pairs_perm q F g.sym,pairs_perm q _ (g.erase a b).sym]
  simp only [duos,total_cons,t,m.2.2,l,unchanged F u v]
  omega

end Ternary.Rosybill
