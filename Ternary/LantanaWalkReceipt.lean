import Ternary.LantanaFacesAllowance

/-! The induced payoff on tails counts all completing head pairs. -/
namespace Ternary.LantanaWalk
open Cycle Lift
set_option maxHeartbeats 19760000
set_option maxRecDepth 19766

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

def slide (W : List (List α) → Nat) (x : List α) (A : List (List α)) :=
  forward (fun i j => W ([i,j]::A)) x

theorem affine (W : List (List α) → Nat) (x : List α) (A : List (List α))
    (w : α → α → Nat) (h : ∀ i j, w i j ≤ s + W ([i,j]::A)) :
    forward w x ≤ FreesiaScale.cost x.length*s + slide W x A := by
  have b := forward_upper x s 1 w (fun i j => W ([i,j]::A))
    (fun i j => by rw [Nat.one_mul]; exact h i j)
  rw [Nat.one_mul] at b
  exact b

end Ternary.LantanaWalk
