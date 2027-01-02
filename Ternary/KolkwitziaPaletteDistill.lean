import Ternary.KolkwitziaLookupApply

/-! Remove any multiplicities of a palette without using a decision procedure on its values. -/
namespace Ternary.KolkwitziaPalette
open Cycle Lift
set_option maxHeartbeats 19310000
set_option maxRecDepth 19316

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount

theorem distill (C : List β) :
    ∃ T : List β, T.Nodup ∧ T.length≤C.length ∧ C ⊆ T := by
  induction C with
  | nil => exact ⟨[],by simp, Nat.le_refl _,by simp⟩
  | cons a C ih =>
    obtain ⟨T,h,u,v⟩ := ih
    by_cases e : a ∈ T
    · refine ⟨T,h,by simp; omega,?_⟩
      intro b hb
      exact (List.mem_cons.mp hb).elim (fun r => r.symm ▸ e) (v ·)
    · refine ⟨a::T,List.nodup_cons.mpr ⟨e,h⟩,by simpa using u,?_⟩
      intro b hb
      exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp_right (fun r => v r))

end Ternary.KolkwitziaPalette
