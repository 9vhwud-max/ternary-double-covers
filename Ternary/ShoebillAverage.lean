import Ternary.ShoebillPointed

/-! A binomial certificate from all orders, without enumerating permutations. -/
namespace Ternary.Shoebill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

theorem constant_sum (d z : Nat) : sumI (fun _ : Fin d => z)=d*z := by
  induction d with
  | zero => exact (Nat.zero_mul _).symm
  | succ d ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]

/-- Average a lower bound valid in every order. Repetitions in the family are allowed. -/
theorem average {k w : Nat} {v : α → Rate (d+k)}
    (h : ∀ R, w≤total S (fun a => (v a).sample (k:=k) (d:=d) R)) :
    bin (d+k) k*w≤total S (fun a => (v a).measure k) := by
  induction k with
  | zero =>
    rw [bin,Nat.one_mul]
    exact h (Bustard.identity d)
  | succ k ih =>
    have p (i : Fin (d+k+1)) : bin (d+k) k*w≤total S (fun a => ((v a).residual i).measure k) := by
      apply ih
      intro R
      have q := h (push i R)
      simp only [Rate.top_step] at q
      exact q
    have a := sumI_mono p
    rw [constant_sum,←Nat.mul_assoc,bin_step,Nat.mul_assoc] at a
    have l := sumI_swap S (fun i a => ((v a).residual i).measure k)
    simp only [Rate.sum_residual,total_scale] at l
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans a (Nat.le_of_eq l)) (by omega)

end Ternary.Shoebill
