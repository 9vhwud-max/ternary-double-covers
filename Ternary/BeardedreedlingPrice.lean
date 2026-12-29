import Ternary.BeardedreedlingSeparate

/-! Exponential suppression of excess split distance beyond any cap. -/
namespace Ternary.Beardedreedling
open Lower Chart
set_option maxHeartbeats 4330000
set_option maxRecDepth 4336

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
open Owlfinch
open Seagull
def surcharge (k : Nat) (b c a : Box d) :=
  (distance [] b c a-k)*jointCount b c a

noncomputable def badPair (k : Nat) (b c a : Box d) :=
  if live b c ∧ live b a ∧ k<distance [] b c a then 1 else 0

theorem decay (k n : Nat) : 2^(k+2)*(n-k)≤2^(1+n) := by
  by_cases z : n≤k
  · simp [Nat.sub_eq_zero_of_le z]
  have t := Nat.mul_le_mul_left (2^(1+k)) (twice (n-k))
  rw [←Nat.pow_add,show 1+k+(n-k)=1+n by omega,←Nat.mul_assoc,
    ←Nat.pow_succ,show (1+k).succ=k+2 by omega] at t
  exact t

theorem diagonal (b c : Box d) : distance [] b c c=0 := by
  have t : changeAt [] b c c=fun _ => 0 := by funext j;simp [changeAt,differs]
  rw [Owlfinch.distance,t,Meadowlark.uniform_sum,Nat.mul_zero]

theorem quote (h : Double L) (w : L.Perm (b::A)) (u : c∈A) (v : a∈A) (k : Nat) :
    2^(k+2)*surcharge k b c a ≤ 2^d*badPair k b c a := by
  by_cases p : live b c
  · by_cases q : live b a
    · by_cases t : k<distance [] b c a
      · have n : c≠a := by
          intro z
          rw [z,diagonal] at t
          omega
        have m := halving p q (disjoint h w u v n)
        rw [badPair,ite_eq_left ⟨p,q,t⟩,Nat.mul_one,surcharge,←Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (decay k _)) m
      simp [surcharge,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt t)]
    simp [surcharge,jointCount,Owlfinch.together,vanished q,census_const]
  simp [surcharge,jointCount,Owlfinch.together,vanished p,census_const]

end Ternary.Beardedreedling
