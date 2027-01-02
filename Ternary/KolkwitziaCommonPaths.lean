import Ternary.KolkwitziaEqualShared

/-! Give the two possible readings on a one-row array. -/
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

def endWord (z w : α) (t : List α) := t=[z] ∨ t=[w]

theorem last_path {z w : α} {s : List α} (h : s ∈ paths [[z,w]]) : endWord z w s := by
  obtain ⟨a,ha,t,ht,rfl⟩ := paths_cons.mp h
  simp only [paths,List.mem_singleton] at ht
  subst t
  simpa [endWord] using ha

end Ternary.KolkwitziaCommon
