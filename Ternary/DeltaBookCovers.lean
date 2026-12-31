import Ternary.DeltaBookPowers

/-! Actual double covers in every dimension, with a common constant for the selected power. -/
namespace Ternary.DeltaBook
open Cycle Lift
set_option maxHeartbeats 10120000
set_option maxRecDepth 10126

variable {p q h n : Nat}
theorem witnesses (v : p<q) :
    ∃ C : Nat, 0<C ∧ ∀ n : Nat, ∃ L : List (Box n),
      Double L ∧ 2^n≤L.length ∧ n^p*(L.length-2^n)^q≤C*(2^n)^q := by
  obtain ⟨C,u,w⟩ := powers v
  refine ⟨C,u,?_⟩
  intro n
  obtain ⟨e,⟨L,m,j⟩,b⟩ := w n
  refine ⟨L,m,?_,?_⟩
  · rw [j]; exact Nat.le_add_right _ _
  rw [j,Nat.add_sub_cancel_left]
  exact b

theorem near (p : Nat) :
    ∃ C : Nat, 0<C ∧ ∀ n : Nat, ∃ L : List (Box n),
      Double L ∧ 2^n≤L.length ∧ n^p*(L.length-2^n)^(p+1)≤C*(2^n)^(p+1) :=
  witnesses (Nat.lt_succ_self p)

end Ternary.DeltaBook
