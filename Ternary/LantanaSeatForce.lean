import Ternary.LantanaSeatEnd

/-! A strict surplus in the index count forces a positive payoff. -/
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

theorem last_paid {P : List α → Prop} {I : List γ} {f : γ → InkAt α β}
    {W : List (List α) → Nat} (a : Allow 1 s P I f W) (m : s<I.length)
    (i j : α) :
    test (P [i])*test (P [j]) ≤ W [[i,j]] := by
  by_cases hi : P [i]
  · by_cases hj : P [j]
    · have e := a [[i,j]] (by simp [Rows]) rfl
      rw [last_all I f hi hj] at e
      rw [yes hi,yes hj]
      omega
    rw [no hj,Nat.mul_zero]
    exact Nat.zero_le _
  rw [no hi,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.LantanaSeat
