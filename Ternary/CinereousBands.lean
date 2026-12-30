import Ternary.CinereousLadder

/-! A scale for every dimension. -/
namespace Ternary.Cinereous
open Cycle Lift
set_option maxHeartbeats 6510000
set_option maxRecDepth 6516

open Meadowpipit

theorem locate (n : Nat) : n ≤ 5516 ∨ ∃ j : Nat,
    1379*2^(j+1)*2^(j+1) ≤ n ∧ n ≤ 5516*2^(j+1)*2^(j+1) := by
  induction n with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rcases ih with a|⟨j,l,h⟩
    · by_cases u : n+1 ≤ 5516
      · exact Or.inl u
      · exact Or.inr ⟨0,by change 5516 ≤ n+1; omega,by change n+1 ≤ 22064; omega⟩
    right
    by_cases e : n+1 ≤ 5516*2^(j+1)*2^(j+1)
    · exact ⟨j,by omega,e⟩
    have b : 1379*2^(j+1+1)*2^(j+1+1) = 5516*2^(j+1)*2^(j+1) := by
      rw [Nat.pow_succ]; grind
    have f : 5516*2^(j+1+1)*2^(j+1+1) = 4*(5516*2^(j+1)*2^(j+1)) := by
      rw [Nat.pow_succ]; grind
    have p : 0 < 2^(j+1) := Nat.pow_pos (by decide)
    have m : 0 < 5516*2^(j+1)*2^(j+1) := Nat.mul_pos (Nat.mul_pos (by decide) p) p
    exact ⟨j+1,by omega,by omega⟩

end Ternary.Cinereous
