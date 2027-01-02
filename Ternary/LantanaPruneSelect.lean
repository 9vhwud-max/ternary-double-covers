import Ternary.KolkwitziaFixedDemand

/-! Keep one representative per colour and charge all other positions. -/
namespace Ternary.LantanaPrune
open Cycle Lift
set_option maxHeartbeats 19690000
set_option maxRecDepth 19696

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect

theorem prune (w : α → α → Nat) (f : α → β) (x : List α)
    (hits : ∀ i ∈ x, ∀ j ∈ x, f i=f j → 0<w i j) :
    ∃ u : List α, u ⊆ x ∧ (u.map f).Nodup ∧ x.length≤u.length+forward w x := by
  induction x with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons i x ih =>
    obtain ⟨u,sub,nd,cap⟩ := ih (fun a ha b hb =>
      hits a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    rw [forward,List.length_cons]
    by_cases h : f i ∈ u.map f
    · obtain ⟨j,hj,e⟩ := List.mem_map.mp h
      have a := hits i (by simp) j (List.mem_cons_of_mem _ (sub hj)) e.symm
      have b := total_at (w i) (sub hj)
      exact ⟨u,fun _ hv => List.mem_cons_of_mem _ (sub hv),nd,by omega⟩
    refine ⟨i::u,?_,?_,?_⟩
    · intro a ha
      exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (fun r => sub r))
    · exact List.nodup_cons.mpr ⟨h,nd⟩
    rw [List.length_cons]
    omega

end Ternary.LantanaPrune
