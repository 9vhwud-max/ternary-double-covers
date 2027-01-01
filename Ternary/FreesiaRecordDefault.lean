import Ternary.FreesiaVectorUnpack

/-! Pick an avoiding path only where one is present. -/
namespace Ternary.FreesiaRecord
open Cycle Lift
set_option maxHeartbeats 17220000
set_option maxRecDepth 17226

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
open FreesiaVector
noncomputable def avoid (A : List (List α)) (b : α) : List α := by
  classical
  exact if h : ∃ t ∈ paths A, b ∉ t then Classical.choose h else []

theorem avoids {A : List (List α)} {b : α} {t : List α}
    (ht : t ∈ paths A) (mt : b ∉ t) :
    avoid A b ∈ paths A ∧ b ∉ avoid A b := by
  have h : ∃ u ∈ paths A, b ∉ u := ⟨t,ht,mt⟩
  unfold avoid
  rw [dite_eq_left h]
  exact Classical.choose_spec h

end Ternary.FreesiaRecord
