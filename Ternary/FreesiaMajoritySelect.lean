import Ternary.FreesiaMajorityBudget

/-! Choose a colour class with at least the average mass. -/
namespace Ternary.FreesiaMajority
open Cycle Lift
set_option maxHeartbeats 17190000
set_option maxRecDepth 17196

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
theorem choose_class (X : List α) (k : Nat) (P : List α → Prop)
    (g : List α → β) (C : List β) (hg : ∀ t, g t ∈ C) :
    ∃ b, amount X k P ≤ C.length * amount X k (fibre P g b) := by
  let u (b : β) := amount X k (fibre P g b)
  have h := Nat.le_trans (colour_sum X k P g C hg) (sum_peak u C)
  by_cases t : 0<peak C u
  · obtain ⟨b,_,e⟩ := peak_witness u t
    rw [e] at h
    exact ⟨b,h⟩
  have z : peak C u=0 := by omega
  rw [z,Nat.mul_zero] at h
  exact ⟨g [],Nat.le_trans h (Nat.zero_le _)⟩

end Ternary.FreesiaMajority
