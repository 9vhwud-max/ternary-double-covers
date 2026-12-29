import Ternary.SilverwingIsolate

/-! A finished leaf banks a full unit in the doubled inequality. -/
namespace Ternary.Fairywren
open Lower Chart
set_option maxHeartbeats 4300000
set_option maxRecDepth 4306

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
/-- A non-leaf pays q=1 on every mark. A leaf instead banks one unit of slack. -/
def Good (I : List (Fin d)) (b : Box d) (A : List (Box d)) :=
  Packed b A ∧ ∃ q : Nat, q≤1 ∧
    2*billOf I b A+(1-q)*2^d ≤ 2^d*width b A ∧
    ∀ x, Waterthrush.bit b A x=1 → q≤clipped I b A x

def Terminal (I : List (Fin d)) (b : Box d) (A : List (Box d)) :=
  ∀ c∈A, live b c → ∀ i, i∉I → splits i b c=0

theorem terminal_score (h : Terminal I b A) (x : Window d) : score I b A x=0 := by
  have t : fresh I b A x = fun _ => 0 := by
    funext j
    by_cases v : j∈I
    · simp [fresh,v]
    have w : sideSum A b x j=total A (fun _ => 0) := by
      apply Sittella.sum_eq
      intro c m
      by_cases z : live b c
      · rw [h c m z j v,Nat.zero_mul]
      simp [vanished z]
    simp [fresh,localBit,w,v,total_const]
  rw [Silverwing.score,t,Meadowlark.uniform_sum,Nat.mul_zero]

theorem leaf (h : Terminal I b A) (p : Packed b A) : Good I b A := by
  have t : clipped I b A=fun _ => 0 := by
    funext x
    rw [clipped,terminal_score h,Waterthrush.bit]
    omega
  refine ⟨p,0,by decide,?_,fun _ _ => Nat.zero_le _⟩
  have v := Nat.mul_le_mul_left (2^d) (Silverwing.positive p)
  simp only [billOf,t,census_const,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,
    Nat.sub_zero,Nat.one_mul]
  simpa only [Nat.mul_one] using v

end Ternary.Fairywren
