import Ternary.RiverchatInside

/-! Choose the parity-changing slice inside the original window. -/
namespace Ternary.Riverchat
open Lower Chart
set_option maxHeartbeats 3830000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem slice_inside {d : Nat} (c : Window d) (b : Box d) (h : vol c b % 4 = 2) :
    ∃ c' : Window d, vol c' b % 2 = 1 ∧ Inside c' c ∧
      ∀ a, vol c a % 4 = 0 → vol c' a % 2 = 0 := by
  induction d with
  | zero => simp [vol] at h
  | succ d ih =>
    simp only [vol] at h
    rcases overlap_cases c.1 b.1 with hb|hb|hb
    · simp [hb] at h
    · rw [hb, Nat.one_mul] at h
      obtain ⟨c', hb', sub, hall⟩ := ih c.2 b.2 h
      refine ⟨(c.1, c'), by simpa only [vol, hb, Nat.one_mul] using hb', same_head _ sub, ?_⟩
      intro a ha
      simp only [vol] at ha ⊢
      rcases overlap_cases c.1 a.1 with hs|hs|hs
      · simp [hs]
      · rw [hs, Nat.one_mul] at ha ⊢
        exact hall a.2 ha
      · rw [hs]; omega
    · rw [hb] at h
      obtain ⟨x, hx, hzero⟩ := overlap_slice c.1 b.1 hb
      refine ⟨(some x, c.2), ?_, sub_head hb x c.2, ?_⟩
      · simp only [vol, hx, Nat.one_mul]; omega
      intro a ha
      simp only [vol] at ha ⊢
      rcases overlap_cases c.1 a.1 with hs|hs|hs
      · simp [hzero a.1 hs]
      · rw [hs, Nat.one_mul] at ha
        rcases overlap_cases (some x) a.1 with ht|ht|ht <;> rw [ht] <;> omega
      · rw [hs] at ha
        rcases overlap_cases (some x) a.1 with ht|ht|ht <;> rw [ht] <;> omega

end Ternary.Riverchat
