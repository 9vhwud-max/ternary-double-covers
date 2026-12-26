import Ternary.NightjarSurplus

/-! Weighted and unweighted estimates on the entire Boolean cube. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

theorem weighted (h : Covers L) (p : Pure L) (r : Point d) :
    2^d ≤ (d+7) * maskSum d (gap L r) := by
  let w (m : Word Bool d) := ramp (pop m)
  have a : maskSum d (fun m => w m + w m * small L r m) ≤
      maskSum d (fun m => 3*(w m * gap L r m) + 2*(w m * toll (gap L r) m) +
        w m * rev L r m) := by
    apply mask_mono
    intro m
    have e := spend h r m
    rw [no_grant p,Nat.mul_zero,Nat.add_zero] at e
    have t := Nat.mul_le_mul_left (w m) e
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_add,
      Nat.mul_left_comm (w m) 3,Nat.mul_left_comm (w m) 2] at t
    exact t
  unfold w at a
  rw [mask_add,ramp_sum,mask_add,mask_add,grow,grow] at a
  have k := high_charge (gap L r)
  have b := ramp_balance L r
  rw [budget,← surplus h] at b
  have q : (d+3)*2^d ≤ (d*d+10*d+21)*maskSum d (gap L r) := by
    simp only [Nat.add_mul] at a k b ⊢
    omega
  have e : d*d + 10*d + 21 = (d+3)*(d+7) := by
    simp only [Nat.add_mul,Nat.mul_add]; omega
  rw [e,Nat.mul_assoc] at q
  exact Nat.le_of_mul_le_mul_left q (by omega)

theorem pure_level (h : Covers L) (p : Pure L) (r : Point d) :
    2^d ≤ (2*d+3) * maskSum d (gap L r) := by
  have t := issued h r
  rw [funext (no_grant p r),mask_zero] at t
  omega

theorem none_level (h : Covers L) (p : Pure L) (g : Bare L r) :
    2*2^d ≤ (d+4) * maskSum d (gap L r) := by
  by_cases y : d = 0
  · subst d;have := pure_level h p r;omega
  have a : maskSum d (@pop d) ≤ maskSum d (fun m =>
      pop m * gap L r m + pop m * toll (gap L r) m) := by
    apply mask_mono
    intro m
    rw [← Nat.mul_add]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (pop m)).symm)
      (Nat.mul_le_mul_left _ (spend_bare h p g m))
  rw [mask_add] at a
  have k := Nat.le_trans (Nat.mul_le_mul_left 4 a) (bare_charge (gap L r))
  have t : 2 * maskSum d (@pop d) = d * 2^d := mass_pop d
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero y)
  rw [Nat.mul_left_comm d 2,← Nat.mul_assoc d,Nat.mul_add,Nat.mul_comm d 4]
  omega

end Ternary.Nightjar
