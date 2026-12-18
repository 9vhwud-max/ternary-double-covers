import Ternary.Shadow
import Ternary.StepNine

/-! Superposition of the single-layer tests on a rational profile. -/
namespace Ternary.Chart.Relax

def lowScore (k : Nat) := if k ≤ 8 then Step.score k else 5600*k

def lowPrice (n : Nat) (F : Nat → Nat) (k : Nat) :=
  2^k*costWeight (n-k) (fun t => 25200*F t + F (t+1)*lowScore k) 0

def pulse (i j : Nat) := if j=i then 1 else 0

abbrev Paid (h : Nat → Nat → Nat) (D n : Nat) (F : Nat → Nat) :=
  2^n*D*allWeight n (fun t => 50400*F t) 0 ≤ evalPrice h n (lowPrice n F)

variable {h : Nat → Nat → Nat} {D n : Nat}

private theorem add_price (F G : Nat → Nat) (k n : Nat) :
    lowPrice n (fun t => F t + G t) k = lowPrice n F k + lowPrice n G k := by
  unfold lowPrice
  rw [← Nat.mul_add, ← cw_plus]
  exact congrArg _ (congrArg (fun f => costWeight (n-k) f 0) (by funext t; grind))

private theorem paid_add {F G : Nat → Nat} (p : Paid h D n F) (q : Paid h D n G) :
    Paid h D n (fun t => F t + G t) := by
  unfold Paid evalPrice at *
  simp only [weighted, add_price, Nat.mul_add, plus] at *
  exact Nat.add_le_add p q

private theorem paid_zero : Paid h D n (fun _ => 0) := by
  simp [Paid, constant_aw]

private theorem paid_single (i : Nat) (p : Paid h D n (pulse i)) (a : Nat) :
    Paid h D n (fun t => if t=i then a else 0) := by
  induction a with
  | zero => simpa only [ite_self] using (paid_zero (h := h) (D := D) (n := n))
  | succ a ih =>
    rw [show (fun t => if t=i then a.succ else 0) =
        (fun t => (if t=i then a else 0) + pulse i t) by
      funext t; unfold pulse; split <;> simp]
    exact paid_add ih p

/-- The demand only uses layers zero through n. Truncating the price
beyond n can only decrease the right-hand side. -/
theorem paid_all (test : ∀ i : Fin (n+1), Paid h D n (pulse i.val))
    (F : Nat → Nat) : Paid h D n F := by
  let G (m t : Nat) := if t < m then F t else 0
  have partial_test (m : Nat) (hm : m ≤ n+1) : Paid h D n (G m) := by
    induction m with
    | zero => simpa only [G, Nat.not_lt_zero, ite_false] using
        (paid_zero (h := h) (D := D) (n := n))
    | succ m ih =>
      rw [show G (m+1) = (fun t => G m t + if t=m then F m else 0) by
        funext t; unfold G; split <;> split <;> split <;> grind]
      exact paid_add (ih (by omega)) (paid_single m (test ⟨m, hm⟩) (F m))
  have eq : allWeight n (fun t => 50400*F t) 0 =
      allWeight n (fun t => 50400*G (n+1) t) 0 := by
    rw [weighted,weighted]
    apply agree
    intro k r e
    simp [G,show k < n+1 by omega]
  unfold Paid
  rw [eq]
  apply Nat.le_trans (partial_test (n+1) (Nat.le_refl _))
  apply monotone
  intro k r _
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply cw_le
  intro t _ _
  have le (j : Nat) : G (n+1) j ≤ F j := by unfold G; split <;> omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (le t)) (Nat.mul_le_mul_right _ (le (t+1)))

end Ternary.Chart.Relax
