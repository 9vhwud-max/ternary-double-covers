import Ternary.NightjarShared

/-! Strictness at all protected mixed roots, including when the high-face count is zero. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

theorem entry (f : Word Bool d → Nat) (m : Word Bool d) : f m ≤ maskSum d f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [maskSum]
    change f (m.1,m.2) ≤ _
    cases m.1
    · exact Nat.le_trans (ih (fun u => f (false,u)) m.2) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih (fun u => f (true,u)) m.2) (Nat.le_add_left _ _)

theorem extra_points {A M : List (Box d)} (h : DawnMix.Mixed A M) (r : Point d) :
    2^d + maskSum d (bonus A r) ≤ rootPrice A r + rootPrice M r := by
  have t := mask_mono (shared_pay h r)
  have y := surplus (tag_covers h) r
  rw [tag_price] at y
  omega

theorem strict_mixed {A M : List (Box d)} (h : DawnMix.Mixed A M) (r : Point d)
    (p : 0 < A.length) : 2^d < priceSum (tag A M) r := by
  obtain ⟨m,t⟩ := exists_shared A r p
  have e := entry (bonus A r) m
  rw [show bonus A r m = 1 from ite_eq_left t] at e
  have := extra_points h r
  rw [tag_price]
  omega

theorem strict_protected {A M : List (Box d)} (h : DawnMix.Mixed A M) (r : Point d)
    (p : 0 < A.length) (g : Protected (tag A M) r) : 2^d < A.length + M.length := by
  by_cases e : big (tag A M) r = 0
  · have a : priceSum (tag A M) r ≤ (tag A M).length := by
      rw [← Nat.one_mul (tag A M).length,← total_const]
      apply total_le
      intro b m
      have t := member_le m (high r)
      change high r b ≤ big (tag A M) r at t
      rw [e,high] at t
      have k : Root.agreement r b.1 ≤ 1 := by split at t <;> omega
      rw [copies,Nat.sub_eq_zero_of_le k]
      exact Nat.le_refl _
    rw [tag_len] at a
    exact Nat.lt_of_lt_of_le (strict_mixed h r p) a
  · have t := protection (tag_covers h) g
    rw [tag_len] at t;omega

theorem strict_one {A M : List (Box d)} (h : DawnMix.Mixed A M) (r : Point d)
    (p : 0 < A.length) (q : ∀ a ∈ A, Root.agreement r a ≤ 1)
    (v : ∀ b ∈ M, Root.agreement r b ≤ 1) : 2^d < A.length + M.length := by
  have t := strict_mixed h r p
  rw [tag_price,flat_price _ _ q,flat_price _ _ v] at t
  exact t

end Ternary.Nightjar
