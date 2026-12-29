import Ternary.PettybirdBlock

/-! A balanced switch on a region with no crossing opposite changes. -/
namespace Ternary.Mountainwren
open Lower Chart
set_option maxHeartbeats 5230000
set_option maxRecDepth 5236

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot
open Flyrobin
open Pettybird

def Opp (x y a b : Int) :=
  (x < y ∧ b < a) ∨ (y < x ∧ a < b)

theorem split_sum (B : List α) (f g : α → Int) (R : α → Prop)
    (he : zsum B f = zsum B g)
    (hn : ∀ c ∈ B, ∀ u ∈ B, R c → ¬R u → ¬Opp (f c) (g c) (f u) (g u)) :
    zsum B (fun c => if R c then g c else f c) = zsum B f := by
  apply Int.le_antisymm
  · by_cases hv : ∃ c ∈ B, R c ∧ f c < g c
    · obtain ⟨c,hc,hr,hlt⟩ := hv
      rw [he]
      apply zsum_le
      intro u hu
      split
      · exact Int.le_refl _
      · next hs =>
          exact Int.le_of_not_gt fun h => hn c hc u hu hr hs (Or.inl ⟨hlt,h⟩)
    apply zsum_le
    intro c hc
    split
    · next hr =>
        exact Int.le_of_not_gt fun h => hv ⟨c,hc,hr,h⟩
    exact Int.le_refl _
  by_cases hv : ∃ c ∈ B, R c ∧ g c < f c
  · obtain ⟨c,hc,hr,hlt⟩ := hv
    rw [he]
    apply zsum_le
    intro u hu
    split
    · exact Int.le_refl _
    · next hs =>
        exact Int.le_of_not_gt fun h => hn c hc u hu hr hs (Or.inr ⟨hlt,h⟩)
  apply zsum_le
  intro c hc
  split
  · next hr =>
      exact Int.le_of_not_gt fun h => hv ⟨c,hc,hr,h⟩
  exact Int.le_refl _

end Ternary.Mountainwren
