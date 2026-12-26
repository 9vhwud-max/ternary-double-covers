import Ternary.FulmarTotal

/-! The floor for thirteen head axes; quantitative compensation to width twenty-one. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

variable {A : List (Block j d)} {M : List (Box (d+j))}

/-- Overlapping active windows increase the numerical lower bound:
the rounding charge belongs to the union, not to each block. -/
theorem union_bound (v : Valid A) (h : DawnMix.Mixed (stack A) M) (hj : j≤21) :
    2^d*(2^(d+j)+A.length) ≤ 2^d*((stack A).length+M.length) +
      (j*(j+31)/288)*occupied A := by
  have hx := census_mono 1 1
    (f:=fun w => 2^j+active A w)
    (g:=fun w => costAt A M w + j*(j+31)/288*present A w)
    (rounding v h hj)
  rw [census_add,census_add,base_cost,active_total,total_costAt,census_mul] at hx
  rw [Nat.mul_add,occupied]
  exact hx

theorem block_floor (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (hj : j≤21)
    (hc : (j*(j+31)/288)*occupied A ≤ 2^d*A.length) :
    2^(d+j) ≤ (stack A).length + M.length := by
  have hx := union_bound v h hj
  rw [Nat.mul_add] at hx
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d from Nat.pow_pos (by decide))
  omega

/-- No restriction on the tail dimension, activity, or the shapes of the masks. -/
theorem thirteen (v : Valid A) (h : DawnMix.Mixed (stack A) M) (hj : j≤13) :
    2^(d+j) ≤ (stack A).length + M.length := by
  have hw := census_mono 1 1 (f:=fun _ => 2^j) (g:=costAt A M)
    (small_width v h hj)
  rw [base_cost,total_costAt] at hw
  exact Nat.le_of_mul_le_mul_left hw (Nat.pow_pos (by decide))

theorem dense (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (hj : j≤21) (ha : (j*(j+31)/288)*2^d ≤ A.length) :
    2^(d+j) ≤ (stack A).length+M.length := by
  apply block_floor v h hj
  have ht := Nat.mul_le_mul_left (j*(j+31)/288) (active_cap A).2
  rw [Nat.mul_left_comm] at ht
  exact Nat.le_trans ht (Nat.mul_le_mul_left _ ha)

theorem seven (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (hj : j≤7) :
    2^(d+j)+A.length ≤ (stack A).length+M.length := by
  have t : j*(j+31) ≤ 266 := Nat.mul_le_mul (show j≤7 by omega) (show j+31≤38 by omega)
  have hx := union_bound v h (by omega)
  rw [show j*(j+31)/288=0 by omega,Nat.zero_mul,Nat.add_zero] at hx
  exact Nat.le_of_mul_le_mul_left hx (Nat.pow_pos (by decide))

end Ternary.Fulmar
