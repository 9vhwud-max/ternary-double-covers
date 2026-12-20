import Ternary.Pack

/-! Line tickets drawing on the actual unused exterior budget.
A ticket need not stay fixed on any other odd line. -/
namespace Ternary.Active.Refine.Cascade.Adapt
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {k : Nat}
  {x : Window d} {i : Fin d}

noncomputable def need (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  Y L A x * emptyAt L x

noncomputable def bank (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  60 * (Y L A x * (count L x - 1)) + Outer.bonus L A x

theorem base (cov : Double L) (w : ∀ i, A i → sumI (band L A i) ≤ 4) :
    60 * 4^d + census 1 1 (bank L A) =
    60 * (2^d * L.length) + 60 * census 1 1 (need L A) := by
  have a := Outer.four_balance cov w (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [subtotal,Nat.one_mul] at a
  have e (y : Window d) :
      60 * 1 + bank L A y + 60 * (active L A y * count L y) =
      60 * count L y + 60 * need L A y + (60 * active L A y + Outer.bonus L A y) := by
    have := outside_odd (L:=L) (A:=A) y
    unfold bank need emptyAt
    rcases (show (active L A y = 1 ∧ Y L A y = 0) ∨
      (active L A y = 0 ∧ Y L A y = 1) by omega) with ⟨p,q⟩|⟨p,q⟩ <;>
      rw [p,q] <;> split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega
  have t := congrArg (census 1 1) (funext e)
  simp only [census_add,census_mul,census_const,census_count,show 1 + 3 * 1 = 4 by decide] at t
  change 60 * census 1 1 (active L A) + census 1 1 (Outer.bonus L A) =
    60 * census 1 1 (fun y => active L A y * count L y) at a
  omega

/-- The axis weight at a window is the number of tickets issued
there. For the general balance even unproductive lines are legal. -/
noncomputable def load (M : Fin d → Window d → Nat) (x : Window d) :=
  sumI (fun i => allAt i (M i) x)

noncomputable def paid (M : Fin d → Window d → Nat) (P : Window d → Nat)
    (x : Window d) := sumI (fun i => M i x * allAt i P x)

theorem exchange (M : Fin d → Window d → Nat) (P : Window d → Nat) :
    census 1 1 (paid M P) = subtotal (load M) P := by
  have e := congrArg sumI (funext (fun i => line_swap i (M i) P))
  rw [← census_sumI 1 1 (fun i y => M i y * allAt i P y),
      ← census_sumI 1 1 (fun i y => P y * allAt i (M i) y)] at e
  simp only [sumI_mul] at e
  unfold paid subtotal load
  simpa only [Nat.mul_comm (P _)] using e

noncomputable def unused (L : List (Box d)) (A : Fin d → Prop)
    (M : Fin d → Window d → Nat) (P : Window d → Nat) (k : Nat) (y : Window d) :=
  k * bank L A y - load M y * P y

theorem ledger (cov : Double L) (w : ∀ i, A i → sumI (band L A i) ≤ 4)
    {M : Fin d → Window d → Nat} {P : Window d → Nat}
    (budget : ∀ y, load M y * P y ≤ k * bank L A y) :
    k * (60 * 4^d) + census 1 1 (unused L A M P k) + census 1 1 (paid M P) =
    k * (60 * (2^d * L.length)) + k * (60 * census 1 1 (need L A)) := by
  have e (y) : unused L A M P k y + load M y * P y = k * bank L A y :=
    Nat.sub_add_cancel (budget y)
  have t := congrArg (census 1 1) (funext e)
  rw [census_add,census_mul] at t
  rw [exchange, Nat.add_assoc, subtotal, t, ← Nat.mul_add, base cov w,Nat.mul_add]

/-- The denominator k can absorb overlaps; only pointwise budgets
on the payments are required. -/
theorem settle (cov : Double L) (w : ∀ i, A i → sumI (band L A i) ≤ 4) (hk : 0 < k)
    {M : Fin d → Window d → Nat} {P : Window d → Nat}
    (budget : ∀ y, load M y * P y ≤ k * bank L A y)
    (enough : ∀ y, Y L A y = 1 → count L y = 0 → k * 60 ≤ paid M P y) :
    2^d ≤ L.length := by
  have t (y) : k * (60 * need L A y) ≤ paid M P y := by
    by_cases h : count L y = 0
    · by_cases a : Y L A y = 1
      · simpa [need,emptyAt,h,a] using enough y a h
      have := outside_odd (L:=L) (A:=A) y
      simp [need,show Y L A y = 0 by omega]
    simp [need,emptyAt,h]
  have b := census_mono 1 1 t
  rw [census_mul,census_mul] at b
  have := ledger cov w budget
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 60 by decide)
  apply Nat.le_of_mul_le_mul_left _ hk
  omega

end Ternary.Active.Refine.Cascade.Adapt
