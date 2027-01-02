import Ternary.LantanaFacesRow

/-! Separate a fixed allowance from the score that must be paid. -/
namespace Ternary.LantanaFaces
open Cycle Lift
set_option maxHeartbeats 19750000
set_option maxRecDepth 19756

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

def Allow (k s : Nat) (P : List α → Prop) (I : List γ)
    (f : γ → InkAt α β) (W : List (List α) → Nat) :=
  ∀ A, Rows 2 A → A.length=k → score P I f A ≤ s+W A

theorem allowance {P : List α → Prop} {I : List γ} {f : γ → InkAt α β}
    {W : List (List α) → Nat} (a : Allow (k+1) s P I f W)
    {A : List (List α)} (w : Rows 2 A) (l : A.length=k) (i j : α) :
    total I (fun p => price P (f p) A i j) ≤ s + W ([i,j]::A) :=
  a _ (extra_row w i j) (by rw [List.length_cons,l])

end Ternary.LantanaFaces
