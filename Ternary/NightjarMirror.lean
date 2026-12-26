import Ternary.NightjarSlope

/-! Cancel small negative terms by flips on actual exceptional faces. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

/-- A free bit pairs a negative low term with a positive one
whose Hamming level differs by one. -/
theorem term (r : Point d) (a : Item d) (w : Nat → Nat) (k : Nat)
    (s : ∀ i j, i ≤ j + 1 → w i ≤ w j + k) :
    maskSum d (fun m => w (pop m) * low (-bid r m a)) ≤
      maskSum d (fun m => w (pop m) * low (bid r m a)) +
      k * maskSum d (fun m => pos (bid r m a)) := by
  by_cases e : Root.agreement r a.1 = 0
  · have g (m) : low (-bid r m a) = 0 := by
      have := clean_bid e m
      unfold low;split <;> omega
    simp [g]
  have f : ∃ i, Free r a.1 i := by
    apply Classical.byContradiction
    intro h
    exact e (clean_iff.mpr fun i q => h ⟨i,q⟩)
  obtain ⟨i,g⟩ := f
  rw [← mirror (fun m => w (pop m) * low (-bid r m a)) i,← grow,← mask_add]
  apply mask_mono
  intro m
  rw [flip_free (a:=a) g, Int.neg_neg]
  have t := s _ _ (toggle m i).2.2.1
  have j := low_le (bid r m a)
  calc
    _ ≤ (w (pop m)+k)*low (bid r m a) := Nat.mul_le_mul_right _ t
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ j) _

theorem balance (L : List (Item d)) (r : Point d) (w : Nat → Nat) (k : Nat)
    (s : ∀ i j, i ≤ j + 1 → w i ≤ w j + k) :
    maskSum d (fun m => w (pop m)*rev L r m) ≤
    maskSum d (fun m => w (pop m)*small L r m) + k * maskSum d (headways L r) := by
  change _ ≤ _ + k * maskSum d (fun m => headways L r m)
  induction L with
  | nil => simp [rev,small,headways]
  | cons a L ih =>
    have t := term r a w k s
    simp only [small,rev,headways,total_cons,Nat.mul_add,mask_add] at *
    omega

theorem uniform_balance (L : List (Item d)) (r : Point d) :
    maskSum d (rev L r) ≤ maskSum d (small L r) := by
  simpa using balance L r (fun _ => 1) 0 (by intros;omega)

theorem ramp_balance (L : List (Item d)) (r : Point d) :
    maskSum d (fun m => ramp (pop m)*rev L r m) ≤
      maskSum d (fun m => ramp (pop m)*small L r m) + 2 * maskSum d (headways L r) :=
  balance L r ramp 2 (by unfold ramp;intros;omega)

end Ternary.Nightjar
