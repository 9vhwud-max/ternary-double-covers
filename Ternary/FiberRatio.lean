import Ternary.FiberToll
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)}

theorem absent_charge (L : List (Box d)) : 10*census 1 1 (unpaid L) ≤ unused L := by
  have bound (x) :
      10*unpaid L x + sumI (fun i => pureBill L i x) ≤ 10*emptyAt L x := by
    by_cases v : count L x = 0 ∧ ¬ ∃ i, pure L i x
    · have z (i) : pureBill L i x = 0 := ite_eq_right (fun p => v.2 ⟨i,p⟩)
      simp [unpaid,v,z,sumI_zero,emptyAt]
    rw [show unpaid L x = 0 from ite_eq_right v,Nat.mul_zero,Nat.zero_add]
    have b (i : Fin d) : pureBill L i x ≤ 10 * flag L i x := by
      by_cases p : pure L i x
      · simp [pureBill,p,flag,p.1,actual]; omega
      simp [pureBill,p]
    have t := sumI_mono b
    rw [sumI_mul] at t
    exact Nat.le_trans t (Nat.mul_le_mul_left _ (flag_sum L x))
  have t := census_mono 1 1 bound
  rw [census_add,census_mul,census_mul] at t
  unfold unused pureCost holes; omega

theorem heavy_charge (h : Double L) :
    2 * filled L + 2 * census 1 1 (heavy L) ≤ 2^d * L.length := by
  have bound (x) : 2*occupied L x + 2*heavy L x ≤ count L x := by
    have : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    unfold occupied heavy
    split <;> split <;> omega
  have t := census_mono 1 1 bound
  rw [census_add,census_mul,census_mul,census_count] at t
  exact t

theorem fiber_ratio (h : Double L) (w : Five L) :
    (142+133120*d)*2^d ≤ (143+146432*d)*L.length := by
  let B := 11*(2^d*L.length) - 10*4^d
  have mass := (Dispatch.mass h).1
  have rich := heavy_charge h
  have u := strengthened h w
  have e := absent_charge L
  have t := five_balance h w
  have a : 11*census 1 1 (unpaid L) ≤ 6*B := by unfold B; omega
  have b : 22*census 1 1 (heavy L) ≤ B := by unfold B; omega
  have eq : 11*(2^d*L.length) = B + 10*4^d := by unfold B; omega
  have bounds : 22*(census 1 1 (unpaid L)+census 1 1 (heavy L)) ≤ 13*B := by omega
  have mul := Nat.mul_le_mul_left d bounds
  rw [Nat.mul_left_comm _ 22,Nat.mul_left_comm _ 13] at mul
  have count := witness_count h w
  rw [Nat.mul_left_comm _ 1024] at count
  have de := congrArg (fun n => d*n) eq
  change d*(11*(2^d*L.length)) = d*(B+10*4^d) at de
  rw [Nat.mul_add,Nat.mul_left_comm _ 11,Nat.mul_left_comm _ 10] at de
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d),
    Nat.add_mul,Nat.add_mul,Nat.mul_assoc 133120,Nat.mul_assoc 146432]
  omega

end Ternary.Active.Refine.Foot.Offset
