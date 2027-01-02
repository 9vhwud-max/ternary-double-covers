import Ternary.KolkwitziaScoreProfile

/-! Use the counting measure even at an empty list. -/
namespace Ternary.KolkwitziaSquare
open Cycle Lift
set_option maxHeartbeats 19330000
set_option maxRecDepth 19336

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaPalette
open KolkwitziaScore

theorem square_sum (X : List α) (f : α → Nat) :
    (total X f)^2 ≤ X.length * total X (fun x => (f x)^2) := by
  have h := pool_moment X f (show 0<2 by decide)
  by_cases a : 0<X.length
  · apply Nat.le_of_mul_le_mul_left _ a
    rw [←Nat.mul_assoc,←Nat.pow_two X.length]
    exact h
  have z : X=[] := List.eq_nil_of_length_eq_zero (by omega)
  simp [z,total_nil]

end Ternary.KolkwitziaSquare
