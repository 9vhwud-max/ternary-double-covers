import Ternary.BroadwingShallow

/-! Dyadic incidence sizes at a directed end. -/
namespace Ternary.Swamphen
open Lower Chart
set_option maxHeartbeats 4240000
set_option maxRecDepth 4246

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
open Coppersmith
open Broadwing Duskywing
theorem scale_divides (k : Nat) (u : ∀ c∈L, live b c → Saltator.depth b c≤k) :
    2^d ∣ 2^k*total L (headcount b) := by
  induction L with
  | nil => simp
  | cons c A ih =>
    rw [total_cons,Nat.mul_add]
    apply Nat.dvd_add _ (ih fun a m => u a (List.mem_cons_of_mem _ m))
    by_cases v : live b c
    · have h := u c (List.mem_cons_self ..) v
      rw [←Nat.sub_add_cancel h,Nat.pow_add,Nat.mul_assoc,first_bill v]
      exact Nat.dvd_mul_left _ _
    simp [null_end v]

theorem small_end (v : live b c) (u : k≤Saltator.depth b c) :
    2^k*headcount b c≤2^d := by
  have t := Nat.mul_le_mul_right (headcount b c)
    (show 2^k≤2^Saltator.depth b c from Nat.pow_le_pow_right (by decide) u)
  rwa [first_bill v] at t

theorem positive_end (v : live b c) : 0<headcount b c := by
  have t := first_bill v
  apply Classical.byContradiction
  intro x
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt x),Nat.mul_zero] at t
  have := Nat.two_pow_pos d
  omega

end Ternary.Swamphen
