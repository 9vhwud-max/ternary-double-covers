import Ternary.LantanaPruneSelect

/-! The number of discarded positions is bounded by the forward payment. -/
namespace Ternary.LantanaPrune
open Cycle Lift
set_option maxHeartbeats 19690000
set_option maxRecDepth 19696

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect

theorem excess (w : α → α → Nat) (f : α → β) (x : List α) (C : List β)
    (v : ∀ i ∈ x, f i ∈ C) (hits : ∀ i ∈ x, ∀ j ∈ x, f i=f j → 0<w i j) :
    x.length ≤ C.length + forward w x := by
  obtain ⟨u,sub,nd,a⟩ := prune w f x hits
  have e : u.map f ⊆ C := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact v _ (sub hi)
  have h := nd.length_le_of_subset e
  rw [List.length_map] at h
  exact Nat.le_trans a (Nat.add_le_add_right h _)

end Ternary.LantanaPrune
