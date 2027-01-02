import Ternary.GentianTailwindSurface

/-! Positive common denominator for the possible degrees of a finite list. -/
namespace Ternary.HyacinthScale
open Cycle Lift
set_option maxHeartbeats 18270000
set_option maxRecDepth 18276

open Lower Chart
variable {q m d H Y Z : Nat}
def Scale (q m : Nat) : Prop := 0<q ∧ ∀ i, i≤m → i+1∣q

theorem common (m : Nat) : ∃ q, Scale q m := by
  induction m with
  | zero =>
    exact ⟨1,by decide,fun i h => by simp [show i=0 by omega]⟩
  | succ m ih =>
    obtain ⟨q,p,z⟩ := ih
    refine ⟨q*(m+2),Nat.mul_pos p (by omega),?_⟩
    intro i h
    rcases Nat.eq_or_lt_of_le h with e|u
    · subst i
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (z i (by omega)) (Nat.dvd_mul_right _ _)

end Ternary.HyacinthScale
