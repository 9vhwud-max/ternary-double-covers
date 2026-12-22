import Ternary.HaloBernoulli

/-! The relative error is at most one part in 12k+4 unless
the second moment is exponential in the number of full blocks. -/
namespace Ternary.HaloTilt
open Lower DawnMix HaloClip
set_option maxHeartbeats 3600000

theorem scale (k j r : Nat) (pos : 0 < k) (le : r ≤ 4*k) :
    (256*k+1)^j*(base k)^((4*k+1)*j+r) ≤
    2*(256*k)^j*(4^((4*k+1)*j+r)*(weight (64*k+1) (64*k) ((4*k+1)*j+r) (k*j+r))^2) := by
  have e : weight (64*k+1) (64*k) ((4*k+1)*j+r) (k*j+r) =
      (weight (64*k+1) (64*k) (4*k+1) k)^j*weight (64*k+1) (64*k) r r := by
    unfold weight
    rw [show (4*k+1)*j+r-(k*j+r)=(4*k+1-k)*j by
      rw [Nat.sub_mul,Nat.add_sub_add_right],
      Nat.pow_add (64*k),Nat.pow_mul (64*k+1),Nat.pow_mul (64*k),Nat.mul_pow ((64*k+1)^(4*k+1-k)) _ j,
      Nat.sub_self,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have t := Nat.mul_le_mul (Nat.pow_le_pow_left (blockRate k pos) j) (tailRate k r le)
  rw [Nat.mul_pow,Nat.mul_pow (256*k),Nat.mul_pow (4^(4*k+1)),
      ←Nat.pow_mul (weight _ _ _ _) 2 j,Nat.mul_comm 2 j,Nat.pow_mul (weight _ _ _ _) j 2] at t
  rw [e,Nat.pow_add,Nat.pow_mul,Nat.pow_add 4,Nat.pow_mul 4,Nat.mul_pow _ _ 2]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))

variable {d : Nat} {A M : List (Box (d+3))}

theorem concentration (lo : Floor (d+2)) (h : Mixed A M) (k : Nat) (pos : 0 < k)
    (short : (12*k+4)*(A.length+M.length) ≤ (12*k+3)*2^(d+3)) :
    (256*k+1)^(d/(4*k+1))*(A.length+M.length)^2 ≤
      2*(256*k)^(d/(4*k+1))*overlapMass A M := by
  let j := d/(4*k+1)
  let r := d%(4*k+1)
  have eq : (4*k+1)*j+r=d := Nat.div_add_mod _ _
  have sr : r<4*k+1 := Nat.mod_lt _ (by omega)
  have p : k*j+r ≤ d := by grind
  have cheap : (d-(k*j+r))*(A.length+M.length) ≤ 6*d*2^d := by
    rw [Nat.pow_add] at short
    rw [show d-(k*j+r)=(3*k+1)*j by grind]
    have := Nat.mul_le_mul_left j short
    have := Nat.mul_le_mul_right (2^d) (show (4*k+1)*j ≤ d by omega)
    grind
  have f := geometric lo h (a:=64*k+1) (b:=64*k) (by omega) (by omega) p cheap
  have a := scale k j r pos (by omega)
  rw [eq] at a
  have g := Nat.mul_le_mul_left ((A.length+M.length)^2) a
  have u := Nat.mul_le_mul_left (2*(256*k)^j) f
  have pp : 0 < base k := by unfold base;grind
  change (256*k+1)^j*(A.length+M.length)^2 ≤ 2*(256*k)^j*overlapMass A M
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (base k)^d from Nat.pow_pos pp)
  unfold base at g ⊢
  grind

theorem exclude (lo : Floor (d+2)) (h : Mixed A M) (k : Nat) (pos : 0 < k)
    (s : 2*(256*k)^(d/(4*k+1))*overlapMass A M <
      (256*k+1)^(d/(4*k+1))*(A.length+M.length)^2) :
    (12*k+3)*2^(d+3) < (12*k+4)*(A.length+M.length) := by
  apply Nat.lt_of_not_ge;intro e
  exact Nat.not_lt_of_ge (concentration lo h k pos e) s

end Ternary.HaloTilt
