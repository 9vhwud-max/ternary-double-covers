import Ternary.LantanaSplitInstance

/-! If the two remaining letters are accepted, every index scores. -/
namespace Ternary.LantanaSeat
open Cycle Lift
set_option maxHeartbeats 19790000
set_option maxRecDepth 19796

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack
open LantanaRecord
open LantanaGrid
open LantanaFaces
open LantanaWalk
open LantanaExchange
open LantanaSplit

theorem last_all (I : List γ) (f : γ → InkAt α β) {P : List α → Prop}
    {a b : α} (ha : P [a]) (hb : P [b]) :
    score P I f [[a,b]]=I.length := by
  have e (i : γ) : Aligned P (f i) [[a,b]] := by
    refine ⟨?_,(KolkwitziaCommon.last_ok a b (f i)).2⟩
    intro t ht
    rcases KolkwitziaCommon.last_path ht with rfl|rfl
    · exact ha
    · exact hb
  unfold LantanaGrid.score
  have t := equal_on I (f:=fun i => test (Aligned P (f i) [[a,b]]))
    (g:=fun _ => 1) (fun i _ => yes (e i))
  rw [total_const,Nat.one_mul] at t
  exact t

end Ternary.LantanaSeat
