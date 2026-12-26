import Ternary.GannetSlice

/-! Two nonroot evaluations with no negative contributions. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}

theorem replace_norm {t : Test d} (h : norm t) (i : Fin d) (x : Fin 3) :
    norm (put t i (atLetter x)) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨(by decide : ∀ x : Fin 3, atLetter x 0 + atLetter x 1 + atLetter x 2 = 1) x,h.2⟩
    | succ i => exact ⟨h.1,ih h.2 i⟩

theorem act_point (s : Side) (x : Fin 3) : act (atLetter x) s = s.hit x := by
  cases s <;> rename_i y <;> revert x y <;> decide

def offer (r : Point d) (m : Word Bool d) (i : Fin d) (x : Fin 3) (a : Item d) :=
  stub r m i a * (Side.hit (axis a.1 i) x : Int)

theorem bond (h : Covers L) (r : Point d) (m : Word Bool d) (i : Fin d) (x : Fin 3) :
    zsum L (offer r m i x) = 2 := by
  have ht := probe_sum (replace_norm (tests_norm r m) i x) h
  unfold offer
  simpa only [apart_put,act_point,stub,Int.mul_assoc] using ht

def Clear (L : List (Item d)) (r : Point d) (m : Word Bool d) (i : Fin d) :=
  ∀ a ∈ L, bid r m a < 0 ∨ bid r (other m i) a < 0 → axis a.1 i = .one (axis r i)

theorem stub_nonneg (hc : Clear L r m i) (ha : a∈L)
    (hne : axis a.1 i ≠ .one (axis r i)) : 0 ≤ stub r m i a := by
  have h₀ : 0 ≤ bid r m a :=
    Int.le_of_not_gt fun t => hne (hc a ha (.inl t))
  have h₁ : 0 ≤ bid r (other m i) a :=
    Int.le_of_not_gt fun t => hne (hc a ha (.inr t))
  rw [bid_here r m i a] at h₀
  rw [bid_there] at h₁
  have ht := signs _ _ hne (axis m i)
  by_cases e : stub r m i a < 0
  · have hv := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt e)
      (show 0 ≤ cell (axis r i) (axis a.1 i) (axis m i) +
        cell (axis r i) (axis a.1 i) (!axis m i) - 1 by omega)
    rw [Int.mul_sub,Int.mul_add,Int.mul_one] at hv
    omega
  omega

theorem offer_nonneg (hc : Clear L r m i) {x : Fin 3} (hx : x≠axis r i)
    (a : Item d) (ha : a∈L) : 0 ≤ offer r m i x a := by
  by_cases h : axis a.1 i = .one (axis r i)
  · simp [offer,h,Side.hit,hx]
  exact Int.mul_nonneg (stub_nonneg hc ha h) (Int.natCast_nonneg _)

end Ternary.Gannet
