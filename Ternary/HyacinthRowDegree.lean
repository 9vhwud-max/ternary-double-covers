import Ternary.HyacinthRowGraph

/-! Positive degree is exactly incidence with a listed vertex. -/
namespace Ternary.HyacinthRow
open Cycle Lift
set_option maxHeartbeats 18350000
set_option maxRecDepth 18356

open Lower Chart
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
variable {α : Type} {L U : List α} {G : α → α → Bool} {b c : α}
variable {m q : Nat}
theorem incidence : 0<deg G L b ↔ ∃ c∈L, G b c=true := by
  constructor
  · intro p
    obtain ⟨c,h⟩ := List.exists_mem_of_length_pos p
    exact ⟨c,List.mem_filter.mp h⟩
  · rintro ⟨c,h,e⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨h,e⟩)

theorem member : b∈vertices G L ↔ b∈L ∧ 0<deg G L b := by
  simp [vertices,active]

end Ternary.HyacinthRow
