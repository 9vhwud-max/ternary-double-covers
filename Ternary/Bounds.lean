import Ternary.Lift

/-! Exact iteration and an integer, quantitative form of the limsup bound. -/
namespace Ternary
open Cycle

/-- Exact size after t blocks of width j, starting from a doubled partition.
    The parameter k is 2j−2, so that the fixed-point numerator is k+2. -/
theorem iterate_size {j k : Nat} (hj : 2*j = k+2) (r t : Nat) :
    ∃ m, Realized (r + j*t) m ∧
      (k+1)*m = (k+2)*2^(r+j*t) + k*(masks j).length^t*2^r := by
  have hw := len_masks j (by omega)
  have ha : (k+1) + (masks j).length = 2^j := by omega
  induction t with
  | zero =>
    refine ⟨_, trivial_cover r, ?_⟩
    simp only [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    grind
  | succ t ih =>
    obtain ⟨m, h, hm⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨_, h.step j, ?_⟩
    rw [Nat.pow_add 2 (r+j*t) j, Nat.pow_succ _ t, hj, ← ha]
    have aux := congrArg (fun z => (masks j).length*z) hm
    grind

/-- Integer analogue of a Bernoulli bound, with no division at c = 0. -/
private theorem decay (A a c : Nat) (h : a+c=A) (t : Nat) :
    (A + t*a)*c^t ≤ A*A^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have localBound : (A + (t+1)*a)*c ≤ (A+t*a)*A := by
      have hx : 0 ≤ (t+1)*a*a := Nat.zero_le _
      calc
        _ ≤ (A + (t+1)*a)*c + (t+1)*a*a := Nat.le_add_right _ _
        _ = _ := by rw [← h]; grind
    rw [Nat.pow_succ c, Nat.pow_succ A]
    calc
      _ = ((A + (t+1)*a)*c)*c^t := by ac_rfl
      _ ≤ (A+t*a)*A*c^t := Nat.mul_le_mul_right _ localBound
      _ = (A+t*a)*c^t*A := by ac_rfl
      _ ≤ A*A^t*A := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

private theorem shrink {A k c : Nat} (ha : 0 < A) (h : (k+1)+c=A) :
    k*k*c^(2*A) ≤ A^(2*A) := by
  have hd := decay A (k+1) c h A
  have hk : A*k ≤ A + A*(k+1) := by rw [Nat.mul_succ]; omega
  have h1 : k*c^A ≤ A^A := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hk) hd
  rw [Nat.two_mul, Nat.pow_add, Nat.pow_add]
  calc
    _ = (k*c^A)*(k*c^A) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul h1 h1

/-- At most (1 + 1/(2j−2))·2^d boxes, for d ≥ 2j·2^j and j ≥ 2. -/
theorem quantitative {d j : Nat} (hj : 2 ≤ j) (hd : 2*j*2^j ≤ d) :
    ∃ L : List (Box d), Double L ∧ (2*j-2)*L.length ≤ (2*j-1)*2^d := by
  let k := 2*j-2
  let r := d - j*(2*2^j)
  have he : 2*j = k+2 := by unfold k; omega
  have ht : 2*j*2^j = j*(2*2^j) := by ac_rfl
  have hr : r + j*(2*2^j) = d := by unfold r; omega
  obtain ⟨m, hm, hs⟩ := iterate_size he r (2*2^j)
  rw [hr] at hm hs
  have hc : (k+1) + (masks j).length = 2^j := by
    have hw := len_masks j (by omega)
    omega
  have htiny : k*k*(masks j).length^(2*2^j)*2^r ≤ 2^d := by
    have hx := Nat.mul_le_mul_right (2^r) (shrink (Nat.two_pow_pos j) hc)
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm _ r, hr] at hx
    exact hx
  obtain ⟨L, hL, hl⟩ := hm
  refine ⟨L, hL, ?_⟩
  rw [hl, show 2*j-1 = k+1 by omega]
  change k*m ≤ (k+1)*2^d
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  calc
    _ = k*((k+1)*m) := by ac_rfl
    _ = k*(k+2)*2^d + k*k*(masks j).length^(2*2^j)*2^r := by rw [hs]; grind
    _ ≤ k*(k+2)*2^d + 2^d := Nat.add_le_add_left htiny _
    _ = _ := by grind

/-- Uniform tail bound for every positive integer precision n.
    Equivalently, limsup f(d)/2^d ≤ 1. No real-number library is needed. -/
theorem asymptotic_upper (n : Nat) (hn : 0 < n) :
    ∃ D, ∀ d ≥ D, ∃ L : List (Box d), Double L ∧ n*L.length ≤ (n+1)*2^d := by
  refine ⟨2*(n+1)*2^(n+1), ?_⟩
  intro d hd
  obtain ⟨L, h, hl⟩ := quantitative (j := n+1) (by omega) hd
  refine ⟨L, h, ?_⟩
  rw [show 2*(n+1)-2 = 2*n by omega, show 2*(n+1)-1 = 2*n+1 by omega,
      Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc] at hl
  rw [Nat.add_mul, Nat.one_mul]
  have hp := Nat.two_pow_pos d
  omega

end Ternary
