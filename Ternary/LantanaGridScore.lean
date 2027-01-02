import Ternary.LantanaRecordSuffix

/-! Count the successful indices of one array. -/
namespace Ternary.LantanaGrid
open Cycle Lift
set_option maxHeartbeats 19740000
set_option maxRecDepth 19746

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

noncomputable def score (P : List α → Prop) (I : List γ)
    (f : γ → InkAt α β) (A : List (List α)) :=
  total I (fun i => test (Aligned P (f i) A))

theorem score_max (P : List α → Prop) (I : List γ)
    (f : γ → InkAt α β) (A : List (List α)) :
    score P I f A ≤ I.length := by
  have h := total_le I (fun i => test (Aligned P (f i) A)) (fun _ => 1)
    (fun _ _ => bit _)
  rw [total_const,Nat.one_mul] at h
  exact h

end Ternary.LantanaGrid
