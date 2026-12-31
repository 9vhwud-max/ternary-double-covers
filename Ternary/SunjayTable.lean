import Ternary.KitejaySeparate

/-! A strict bound on five arbitrary words including constant columns. -/
namespace Ternary.Sunjay
open Cycle Lift
set_option maxHeartbeats 7140000
set_option maxRecDepth 7146

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay
open Sandjay
open Kitejay

theorem average_floor (M : Bits d) (g : Ledger d) (n : Nat)
    (p : ∀ y, n ≤ cost (portion M y g)) : n≤cost g := by
  have h := mono (fun _ => n) (fun y => cost (portion M y g)) p
  rw [Marshjay.const,Kitejay.total] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

theorem strict (W : Labels d) (g : Ledger d) (h : Covers W g 2) :
    2^d<cost g := by
  apply average_floor (fixedMask W)
  intro y
  exact variable_strict _ _ (cover_pin h y) (varies W)

theorem scaled (W : Labels d) (g : Ledger d) (h : Covers W g k)
    (p : 3≤k) : 5*2^d≤4*cost g := by
  have z (y : Bits d) : 5*2^d ≤ 4*cost (portion (fixedMask W) y g) := by
    rcases alternative _ _ (cover_pin h y) (varies W) with v|v
    · have m := Nat.mul_le_mul_left (2^d) p
      omega
    exact v
  have v := mono (fun _ => 5*2^d) (fun y => 4*cost (portion (fixedMask W) y g)) z
  rw [Marshjay.const,Marshjay.mul,Kitejay.total,Nat.mul_left_comm 4] at v
  exact Nat.le_of_mul_le_mul_left v (Nat.pow_pos (by decide))

end Ternary.Sunjay
