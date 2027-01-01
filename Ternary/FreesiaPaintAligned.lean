import Ternary.FreesiaPaintPalette

/-! A condition on all off-path labels. -/
namespace Ternary.FreesiaPaint
open Cycle Lift
set_option maxHeartbeats 17180000
set_option maxRecDepth 17186

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
/-- At a vertex, all transversals omitting it give the same label there. -/
def Aligned (P : List α → Prop) (f : InkAt α β) (A : List (List α)) :=
  Complete P A ∧
  ∀ b ∈ A.flatten, ∀ t ∈ paths A, ∀ u ∈ paths A,
    b ∉ t → b ∉ u → f t b=f u b

noncomputable def cubes (X : List α) (r : Nat) (P : List α → Prop)
    (f : InkAt α β) :=
  total (sample r (sample 2 X)) (fun A => test (Aligned P f A))

theorem aligned_nil (P : List α → Prop) (f : InkAt α β) :
    Aligned P f [] ↔ P [] := by
  simp [Aligned, Complete, paths]

end Ternary.FreesiaPaint
