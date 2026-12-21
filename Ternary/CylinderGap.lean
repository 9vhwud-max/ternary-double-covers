import Ternary.CylinderCost

namespace Ternary.Active.Refine.Foot.Offset.Free.Cylinder
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

theorem pascal (L : List (Box d)) (k : Nat) :
    pop (extend L) k = pop L k + if k = 0 then 0 else pop L (k-1) := by
  unfold pop; rw [sum_step]
  cases k with
  | zero =>
    simp only [ite_true,Nat.add_zero]
    apply congrArg (total L); funext b
    change small 0 b + (if pairs b + 1 ≤ 0 then 1 else 0) = small 0 b
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,←total_plus]
    apply congrArg (total L); funext b
    change small (k+1) b + (if pairs b + 1 ≤ k+1 then 1 else 0) = _
    simp [small]

private def row : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, k => row n k + if k = 0 then 0 else row n (k-1)

private theorem envelope (r k : Nat) : pop (tower r) k ≤ 269 * row r k := by
  induction r generalizing k with
  | zero =>
    have a : pop Wheel.cover k ≤ total Wheel.cover (fun _ => 1) := by
      apply total_le; intro b _
      unfold small; split <;> decide
    rw [total_const,Wheel.size] at a
    exact a
  | succ n ih =>
    change pop (extend (tower n)) k ≤ _
    rw [pascal,row]
    have := ih k; have := ih (k-1)
    split <;> omega

private theorem control (k : Nat) :
    let r := 26+2*k
    row r 0 ≤ 2^k ∧ row r 1 ≤ 27*2^k ∧ row r 2 ≤ 352*2^k ∧ row r 3 ≤ 2952*2^k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    dsimp only at *
    rw [show 26+2*(k+1)=26+2*k+2 by omega,Nat.pow_succ]
    simp only [row,Nat.succ_ne_zero,ite_true,ite_false,Nat.reduceSub]
    omega

theorem few (k : Nat) : pop (tower (26+2*k)) 3 ≤ 269 * (2952 * 2^k) :=
  Nat.le_trans (envelope _ 3) (Nat.mul_le_mul_left 269 (control k).2.2.2)

theorem ample (r : Nat) : 2^(5+r) < (tower r).length := by
  rw [boxes,Nat.pow_add]
  have := Nat.two_pow_pos r
  omega

private theorem arithmetic (k : Nat) :
    2^k * (36 * (2^(5+(26+2*k)) * (269 * (2952 * 2^k)))) < 16 * 4^(26+2*k) := by
  rw [Nat.pow_add 2 5,show 4 = 2*2 by rfl,Nat.mul_pow]
  have h := Nat.two_pow_pos (26+2*k)
  rw [show 2^k * (36 * (2^5 * 2^(26+2*k) * (269 * (2952 * 2^k)))) =
      (36 * 2^5 * 269 * 2952 * (2^k * 2^k)) * 2^(26+2*k) by ac_rfl,←Nat.mul_assoc 16]
  apply Nat.mul_lt_mul_of_pos_right _ h
  rw [←Nat.pow_add,show k+k = 2*k by omega,Nat.pow_add 2 26]
  have := Nat.two_pow_pos (2*k)
  omega

/-- No fixed multiplier repairs the proposed test for all covers,
even with the five-axis cap. The family has more than 2^d boxes. -/
theorem failure (k : Nat) :
    2^k * chest (tower (26+2*k)) < Cross.bill (tower (26+2*k)) := by
  have t := few k
  have u := Nat.le_trans (cap _) (Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left _ t))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^k) u)
    (Nat.lt_of_lt_of_le (arithmetic k) (debt _))

theorem separation (k : Nat) :
    let n := 5+(26+2*k)
    ∃ L : List (Box n), Double L ∧ Five L ∧ 2^n < L.length ∧
      2^k * (4 * (2^n * total L rate) + Cross.bonusAll L) < Cross.bill L :=
  ⟨tower _,cover _,five _,ample _,failure k⟩

theorem example31 :
    ∃ L : List (Box 31), Double L ∧ Five L ∧ 2^31 < L.length ∧
      4 * (2^31 * total L rate) + Cross.bonusAll L < Cross.bill L := by
  obtain ⟨L,h,w,t,u⟩ := separation 0
  rw [Nat.pow_zero,Nat.one_mul] at u
  exact ⟨L,h,w,t,u⟩

end Ternary.Active.Refine.Foot.Offset.Free.Cylinder
