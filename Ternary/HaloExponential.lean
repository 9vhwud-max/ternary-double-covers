import Ternary.HaloPeak

/-! A concrete exponential obstruction to a one-per-mille deficit. -/
namespace Ternary.HaloTilt
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 2000

private theorem block :
    2001*(3*499*499+498*498)^333 ≤
      2000*(4^333*(weight 499 498 333 83)^2) := by decide +kernel

private theorem remainder (r : Nat) (small : r < 333) :
    (3*499*499+498*498)^r ≤ 4*(4^r*(weight 499 498 r r)^2) := by
  have le : 3*499*499+498*498 ≤ 4*499^2 := by decide
  have h : 499^(2*332) ≤ 4*498^(2*332) := by decide +kernel
  have p := Nat.pow_le_pow_left (show 498 ≤ 499 by decide) (2*(332-r))
  have g : 499^(2*r) ≤ 4*498^(2*r) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 498^(2*(332-r)) from Nat.pow_pos (by decide))
    rw [Nat.mul_assoc 4,←Nat.pow_add,show 2*r+2*(332-r)=2*332 by omega]
    apply Nat.le_trans _ h
    have u := Nat.mul_le_mul_left (499^(2*r)) p
    rw [←Nat.pow_add,show 2*r+2*(332-r)=2*332 by omega] at u
    exact u
  have e := Nat.pow_le_pow_left le r
  rw [Nat.mul_pow,←Nat.pow_mul] at e
  apply Nat.le_trans e
  unfold weight
  rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,←Nat.pow_mul,Nat.mul_comm r 2,Nat.mul_left_comm 4]
  exact Nat.mul_le_mul_left _ g

private theorem rate (j r : Nat) (sr : r < 333) :
    2001^j*(3*499*499+498*498)^(333*j+r) ≤
    4*2000^j*(4^(333*j+r)*(weight 499 498 (333*j+r) (83*j+r))^2) := by
  have e : weight 499 498 (333*j+r) (83*j+r) =
      (weight 499 498 333 83)^j*weight 499 498 r r := by
    unfold weight
    rw [show 333*j+r-(83*j+r)=(333-83)*j by omega,
      Nat.pow_add 498,Nat.pow_mul 499,Nat.pow_mul 498,Nat.mul_pow,
      Nat.sub_self,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have t := Nat.mul_le_mul (Nat.pow_le_pow_left block j) (remainder r sr)
  rw [Nat.mul_pow,Nat.mul_pow 2000,Nat.mul_pow (4^333),←Nat.pow_mul (weight _ _ _ _) 2 j,
      Nat.mul_comm 2 j,Nat.pow_mul (weight _ _ _ _) j 2] at t
  rw [e,Nat.pow_add,Nat.pow_mul,Nat.pow_add 4,Nat.pow_mul 4,Nat.mul_pow]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))

variable {d : Nat} {A M : List (Box (d+3))}

theorem exponential (lo : Floor (d+2)) (h : Mixed A M)
    (short : 1000*(A.length+M.length) ≤ 999*2^(d+3)) :
    2001^(d/333)*(A.length+M.length)^2 ≤
      4*2000^(d/333)*overlapMass A M := by
  let j := d/333
  let r := d%333
  have eq : 333*j+r=d := Nat.div_add_mod _ _
  have sr : r<333 := Nat.mod_lt _ (by decide)
  have p : 83*j+r ≤ d := by omega
  have cheap : (d-(83*j+r))*(A.length+M.length) ≤ 6*d*2^d := by
    rw [Nat.pow_add] at short
    rw [show d-(83*j+r)=250*j by omega]
    have := Nat.mul_le_mul_left j short
    have := Nat.mul_le_mul_right (2^d) (show 333*j ≤ d by omega)
    grind
  have f := geometric lo h (a:=499) (b:=498) (by decide) (by decide) p cheap
  have a := rate j r sr
  rw [eq] at a
  have g := Nat.mul_le_mul_left ((A.length+M.length)^2) a
  have u := Nat.mul_le_mul_left (4*2000^j) f
  change 2001^j*(A.length+M.length)^2 ≤ 4*2000^j*overlapMass A M
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (3*499*499+498*498)^d from Nat.pow_pos (by decide))
  grind

theorem perMille (lo : Floor (d+2)) (h : Mixed A M)
    (sparse : 4*2000^(d/333)*overlapMass A M < 2001^(d/333)*(A.length+M.length)^2) :
    999*2^(d+3) < 1000*(A.length+M.length) := by
  apply Nat.lt_of_not_ge;intro bad
  exact Nat.not_lt_of_ge (exponential lo h bad) sparse

end Ternary.HaloTilt
