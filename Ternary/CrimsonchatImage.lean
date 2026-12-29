import Ternary.CrimsonchatPool

/-! Pool exactly equal projected boxes and extract witnesses of either sign. -/
namespace Ternary.Crimsonchat
open Lower Chart
set_option maxHeartbeats 5080000
set_option maxRecDepth 5086

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}
theorem negative_member {β : Type} {f : α → β} {A : List α}
    {w : α → Int} {c : β} (h : netAt A f w c < 0) :
    ∃ a ∈ A, f a = c ∧ w a < 0 := by
  apply Classical.byContradiction
  intro hne
  apply Int.not_le_of_gt h
  apply zsum_nonneg
  intro a ha
  split
  · next e =>
      exact Int.le_of_not_gt (fun he => hne ⟨a,ha,e,he⟩)
  exact Int.le_refl _

def key (q : Panel d) (a : Item d) := retain q a.1

noncomputable def images (L : List (Item d)) (q : Panel d) :=
  keys (key q) L

noncomputable def net (L : List (Item d)) (q : Panel d) (r : Point d) :=
  netAt L (key q) (amount q r)

theorem pooled (h : Covers L) (q : Panel d) (r : Point d) (p : Point (left q)) :
    zsum (images L q) (fun c => net L q r c * (hit c p : Int)) = 2 := by
  unfold images net
  rw [by_key]
  exact projected h q r p

end Ternary.Crimsonchat
