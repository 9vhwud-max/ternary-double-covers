import Ternary.KolkwitziaWinnerAgreement

/-! An equal signature on the last row restores an aligned square. -/
namespace Ternary.KolkwitziaEntry
open Cycle Lift
set_option maxHeartbeats 19370000
set_option maxRecDepth 19376

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner

theorem restore_two {f : InkAt α β} {y : List α} {R : List α → Prop}
    {z w a b : α} (hz : accepts R y z) (hw : accepts R y w)
    (h : traceWord f y z=traceWord f y w) (ha : a ∈ y) (hb : b ∈ y)
    (same : signature f [[z,w]] a=signature f [[z,w]] b) :
    Aligned R f [[a,b],[z,w]] := by
  have sub := both ha hb
  constructor
  · rw [Dotterel.front]
    intro i hi u hu
    rcases last_path hu with rfl|rfl
    · exact hz i (sub hi)
    · exact hw i (sub hi)
  intro i hi v hv u hu
  obtain ⟨p,hp,r,hr,rfl⟩ := paths_cons.mp hv
  obtain ⟨s,hs,t,ht,rfl⟩ := paths_cons.mp hu
  simp only [List.mem_cons,not_or]
  rintro ⟨up,mr⟩ ⟨us,mt⟩
  rw [List.flatten_cons,List.mem_append] at hi
  rcases hi with hi|hi
  · have e := unique_head hi hp hs up us
    subst s
    exact last_same h (sub hp) (sub hi) (Ne.symm up) hr ht
  exact by_record (last_ok z w (bundle f y)) (sub hp) (sub hs)
    hi (same_record same hp hs) hr ht mr mt

end Ternary.KolkwitziaEntry
