import Ternary.DeltaPatchGap

/-! Every rational relative error exponent below unity. -/
namespace Ternary.DeltaBook
open Cycle Lift
set_option maxHeartbeats 10120000
set_option maxRecDepth 10126

variable {p q h n : Nat}
theorem rate (v : p<q) : ReefProof.Rate p q :=
  DeltaScore.rate (h:=DeltaPatch.levels p) (Nat.pow_pos (by decide)) (DeltaPatch.gap v)

theorem powers (v : p<q) :
    ∃ C : Nat, 0<C ∧ ∀ n : Nat, ∃ e : Nat,
      Realized n (2^n+e) ∧ n^p*e^q≤C*(2^n)^q := rate v

end Ternary.DeltaBook
