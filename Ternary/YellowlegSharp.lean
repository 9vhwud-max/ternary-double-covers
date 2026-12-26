import Ternary.YellowlegFluctuation

/-! A matching order of loss on true ordinary double covers. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

def cheap (B : List (Box d)) :=
  total (row d) (flow (tag B []) (home d) (face d))

/-- Matching orders: the first term is exactly half of the nominal
mass, and the loss really is of order sqrt d times the volume. -/
theorem sharpness (d : Nat) :
    ∃ B : List (Box d), Double B ∧ face d ∈ B ∧
      matchesAt (home d) (face d) = 0 ∧ bridges (home d) (face d) = d ∧
      ∃ z, 2*cheap B + z = d*2^d ∧
        2^d*2^d*d ≤ 2*(z*z) ∧ 5*(z*z) ≤ 7*(2^d*2^d)*d := by
  let w : Nat → Nat := fun _ => 1
  let B := exampleList w d
  have t : Double B := example_double w d
  have r := corner_reg d
  have h : face d ∈ B := example_mem w d
  have e : (row d).length = d := (axes_len _ _).trans (corner_size d)
  have s : total (row d) w = d := by rw [show w = (fun _ => 1) from rfl,total_const,e,Nat.one_mul]
  have q : energy (row d) w = d := by simp [energy,w,total_const,e]
  have a : 2*paidAt B w + fluct w d = total (row d) w * 2^d := chosen_paid w t
  have b := fluctuation w d
  have x := weighted_loss (ordinary_squares t h r) w
  have u : paidAt B w = cheap B := by simp [paidAt,payout,cheap,row,w]
  rw [s,u] at a
  rw [q] at b
  refine ⟨B,t,h,r,corner_size d,fluct w d,a,b,?_⟩
  have j : dot (row d) w (flow (tag B []) (home d) (face d)) = cheap B := by
    simp [dot,w,cheap]
  dsimp only at x
  rw [corner_size,← show row d = axes (home d) (face d) from rfl,s,q,j,Nat.mul_comm (2^d) d] at x
  rw [show fluct w d = d*2^d - 2*cheap B by omega]
  exact x

end Ternary.Yellowleg
