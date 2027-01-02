import Ternary.KolkwitziaCommonPaths

/-! Two one-row paths avoiding a common entry coincide. -/
namespace Ternary.KolkwitziaCommon
open Cycle Lift
set_option maxHeartbeats 19350000
set_option maxRecDepth 19356

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual

theorem last_ok (z w : α) (g : InkAt α β) :
    Aligned (endWord z w) g [[z,w]] := by
  refine ⟨fun _ h => last_path h,?_⟩
  intro i hi t ht u hu mt mu
  have a := last_path ht
  have b := last_path hu
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hi
  have eq : t=u := by
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
      simp at hi mt mu ⊢ <;> grind
  rw [eq]

end Ternary.KolkwitziaCommon
