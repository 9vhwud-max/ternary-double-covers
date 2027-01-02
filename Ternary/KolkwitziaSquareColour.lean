import Ternary.KolkwitziaSquareMean

/-! The collision estimate for a palette that can repeat colours. -/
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

theorem colour_collision (X : List α) (C : List β) (g : α → β)
    (v : ∀ x ∈ X, g x ∈ C) (w : α → Nat) :
    (total X w)^2 ≤ C.length * total X (fun x => w x * bucket X g w (g x)) := by
  obtain ⟨T,h,u,l⟩ := distill C
  have hT : ∀ x ∈ X, g x ∈ T := fun x hx => l (v x hx)
  have a := square_sum T (bucket X g w)
  rw [bucket_mass X h hT,bucket_square X h hT] at a
  exact Nat.le_trans a (Nat.mul_le_mul_right _ u)

end Ternary.KolkwitziaSquare
