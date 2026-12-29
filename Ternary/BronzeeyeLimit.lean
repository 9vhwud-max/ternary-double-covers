import Ternary.BronzeeyeWidth

/-! Count only directed arrivals with a positive continuation. -/
namespace Ternary.Bronzeeye
open Lower Chart
set_option maxHeartbeats 4200000
set_option maxRecDepth 4206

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

def Limited (L : List (Box d)) (k : Nat) :=
  ∀ b∈L, ∀ c∈L, supply b c≠0 → width L b c≤k

theorem relax (a : Frogmouth.Limited L k) : Limited L k := by
  intro b u c v m
  apply Nat.le_trans (below _ _ _)
  exact a b u c v (by have := incoming b c;omega)

theorem directional (a : Limited L k) (u : b∈L) (v : c∈L) :
    width L b c*supply b c≤k*supply b c := by
  by_cases m : supply b c=0
  · simp [m]
  exact Nat.mul_le_mul_right _ (a b u c v m)

theorem route_sum (a : Limited L k) : bill L (blocked L) ≤ 2*k*duos L uneven := by
  rw [←Mangotree.scale]
  apply Pinkfoot.duo_le
  intro b u c v
  rw [real_cost u v,←incoming,Nat.mul_assoc,Nat.mul_add k]
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add (directional a u v) (directional a v u))

theorem joint (h : Double L) (a : Limited L k) :
    12*4^d≤2^d*(8*L.length+CometInd.edges L)+
      2*k*(DawnCut.excess L+2*DawnCut.pairsSaved L) := by
  have t := route_sum a
  rw [unevenTotal h] at t
  have := cut_bound h (blocked L)
  omega

end Ternary.Bronzeeye
