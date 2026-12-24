import Ternary.TiliaBridge

/-! The first strict violation by dimension and size occurs at (7,13). -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Wall Elm CometCore Cycle

theorem pure_six : Pure (wide 3) := by
  intro b h
  repeat' (first | exact True.intro | exact False.elim (List.not_mem_nil h) | rcases List.mem_cons.mp h with rfl|h)

theorem first :
    ∃ L : List (Box 7), Pure L ∧ Twice L ∧ L.length = 13 ∧
      CometCore.bill L = 1696 ∧ L.length * 2^7 < CometCore.bill L := by
  have p := pure_six
  have h := Dawn.twiceWide 3
  have l := len_wide 3
  have c := Dawn.billWide 3
  cases e : wide 3 with
  | nil => rw [e] at l;contradiction
  | cons b B =>
    rw [e] at p h l c
    obtain ⟨L,u,v,g,f⟩ := Elm.growNine p h
    exact ⟨L,u,v,by omega,by omega,by omega⟩

end Ternary.Tilia
