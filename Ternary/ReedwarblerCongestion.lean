import Ternary.ReedwarblerTogether

/-! Exact charge for simultaneous arrival, route and split. -/
namespace Ternary.Reedwarbler
open Lower Chart
set_option maxHeartbeats 4210000
set_option maxRecDepth 4216

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}

theorem toll_eq (u : b∈L) (v : c∈L) (i : Fin d) (x : Window d) :
    toll (relay L) i x b c=
      (splits i b c*endMark x b c+splits i c b*endMark x c b) +
      (uses L i x b c*incomingAt x b c+uses L i x c b*incomingAt x c b) := by
  rcases (Stoneturner.column (axis b i) (axis c i)).2.2.2 with m|m
  · have n := (same_side (axis c i) (axis b i)).trans m
    rw [cost_distinct u v x m]
    simp [uses,n,m]
  have n := (same_side (axis c i) (axis b i)).trans m
  have t := common_only m
  rw [cost_common u v x m]
  simp [splits,Stoneturner.drop,m,n,t.2.1,t.2.2]

noncomputable def widthAt (L : List (Box d)) (x : Window d) (b c : Box d) :=
  sumI fun i => uses L i x b c

noncomputable def paid (L : List (Box d)) (b c : Box d) :=
  census 1 1 (fun x => widthAt L x b c*incomingAt x b c)

theorem per_edge (u : b∈L) (v : c∈L) :
    Skatebird.price (relay L) b c=entropy b c+(paid L b c+paid L c b) := by
  unfold Skatebird.price paid widthAt entropy headcount
  simp only [toll_eq u v,census_add,census_mul,sumI_add,Crestedlark.multiply,resolution,
    ←census_sumI]

noncomputable def congestion (L : List (Box d)) :=
  duos L (fun b c => paid L b c+paid L c b)

theorem dynamic (h : Double L) :
    6*4^d≤3*(2^d*L.length)+duos L entropy+congestion L := by
  have w := routing h (relay L)
  rw [Sittella.pairs_eq (fun b u c v => per_edge u v),Crestedlark.add,←Nat.add_assoc] at w
  exact w

theorem degree_bound (h : Double L) :
    12*4^d ≤ 2^d*(8*L.length+CometInd.edges L)+2*congestion L := by
  have t := dynamic h
  have s := tangent_sum h
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 8]
  omega

end Ternary.Reedwarbler
