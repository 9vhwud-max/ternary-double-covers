import Ternary.StreamLift

/-! Cut bounds independent of component sizes. A positive outside a
closed set can use at most two thirds of its budget for that set. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K B : Window d → Nat} {x : Window d}

private theorem blocked (cl : ClosedOn L K) (z : K x = 0) (r : Nat)
    (e : ∀ j, field L j x % 2 = 1 → r ≤ rank L j) : toward L K r x = 0 := by
  unfold toward
  rw [← sumI_zero d]
  apply congrArg sumI; funext i
  by_cases p : Uses L r i x
  · have t : serves L i x := ⟨⟨p.2.1,by rw [p.1]; exact e⟩,p.2.2⟩
    simp [allAt,sum4,sum3,cl x i t,z]
  simp [bill,p]

theorem two_thirds (cov : Double L) (cl : ClosedOn L K) (m : ∀ x, K x ≤ 1)
    (b : Budget L B) (z : K x = 0) (n : Nat) :
    9 * sent L K n x ≤ 2 * (3^n * B x) := by
  have t (r : Nat) :
      (sent L K r x = 0 ∧ left L r x = 3^r ∧ ∀ j, field L j x % 2 = 1 → r ≤ rank L j) ∨
        3 * (3 * sent L K r x + left L r x * B x) ≤ 2 * (3^r * B x) := by
    induction r with
    | zero => exact Or.inl ⟨rfl,rfl,fun _ _ => Nat.zero_le _⟩
    | succ r ih =>
      rcases ih with ⟨s,w,e⟩ | a
      · have h : sent L K (r+1) x = 0 := by simp [sent,blocked cl z r e,s]
        by_cases t : quota L r x = 0
        · left; refine ⟨h,by rw [left,w,t,Nat.sub_zero,Nat.pow_succ],?_⟩
          intro i p
          have y := e i p
          by_cases n : rank L i = r
          · have u : 1 ≤ pop L r x := by
              apply Nat.le_trans _ (sumI_ge _ i)
              simp [bit,n,p]
            unfold quota at t; split at t <;> omega
          omega
        right
        rw [h,left,w,Nat.pow_succ,Nat.mul_right_comm _ _ (B x),
          Nat.mul_right_comm _ 3 (B x)]
        have u := Nat.mul_le_mul_left (3^r * B x) (show 3-quota L r x ≤ 2 by omega)
        omega
      right
      have h := shrink cov m b x r
      rw [Nat.pow_succ,Nat.mul_right_comm _ 3 (B x)]
      omega
  rcases t n with h|h
  · rw [h.1,Nat.mul_zero]; exact Nat.zero_le _
  omega

noncomputable def imports (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  if K x = 0 then sent L K (endRank L) x else 0

/-- Every window set, even one not closed on productive lines. -/
theorem cut (cov : Double L) (m : ∀ x, K x ≤ 1) (b : Budget L B) :
    3^(endRank L) * (6 * subtotal K (emptyAt L)) ≤
      3^(endRank L) * subtotal K B + 3 * census 1 1 (imports L K) := by
  have w (x) : 3 * sent L K (endRank L) x ≤
      3^(endRank L) * (K x * B x) + 3 * imports L K x := by
    by_cases z : K x = 0
    · simp [imports,z]
    have a : K x = 1 := by have := m x; omega
    rw [a,Nat.one_mul]
    have := reserved cov m b x (endRank L); omega
  have r := census_mono 1 1 w
  rw [census_mul,census_add,census_mul,census_mul] at r
  have i := invoice cov K
  unfold subtotal at *
  rw [Nat.mul_left_comm (3^_) 6]
  rw [Nat.mul_assoc 2] at i
  omega

end Ternary.Active.Refine.Stream
