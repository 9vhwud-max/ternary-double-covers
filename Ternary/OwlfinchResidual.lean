import Ternary.OwlfinchHamming

/-! Only disagreements beyond two axes can leave a residual cost. -/
namespace Ternary.Owlfinch
open Lower Chart
set_option maxHeartbeats 4310000
set_option maxRecDepth 4316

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
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
def toll (I : List (Fin d)) (b : Box d) (x : Window d) (c a : Box d) :=
  (distance I b c a-2)*together x b c a

theorem upper (b : Box d) (x : Window d) (A : List (Box d)) (I : List (Fin d)) :
    duos A (fun c a => distance I b c a*together x b c a) ≤
      (marks b A x-1)*marks b A x+duos A (Owlfinch.toll I b x) := by
  rw [←pair_count,←Mangotree.scale,←Crestedlark.add]
  apply Pinkfoot.duo_le
  intro c _ a _
  unfold Owlfinch.toll
  have t := Nat.mul_le_mul_right (together x b c a)
    (show distance I b c a≤2+(distance I b c a-2) by omega)
  rwa [Nat.add_mul] at t

theorem residual (u : Waterthrush.bit b A x=0) (I : List (Fin d)) :
    (marks b A x-1)*clipped I b A x≤duos A (Owlfinch.toll I b x) := by
  have t := Nat.le_trans (hamming u I) (upper b x A I)
  rw [clipped,u,Nat.add_zero,Nat.mul_sub]
  omega

theorem zero_score (h : marks b A x=0) (I : List (Fin d)) : Silverwing.score I b A x=0 := by
  have t : fresh I b A x=fun _ => 0 := by
    funext j
    have := complete b x j A
    unfold fresh localBit
    split <;> omega
  rw [Silverwing.score,t,Meadowlark.uniform_sum,Nat.mul_zero]

theorem unmarked (u : Waterthrush.bit b A x=0) (I : List (Fin d)) :
    clipped I b A x≤duos A (Owlfinch.toll I b x) := by
  by_cases z : marks b A x=0
  · simp [clipped,zero_score z,u]
  have q : 1≤marks b A x-1 := by unfold Waterthrush.bit at u;omega
  have t := Nat.mul_le_mul_right (clipped I b A x) q
  rw [Nat.one_mul] at t
  exact Nat.le_trans t (residual u I)

end Ternary.Owlfinch
