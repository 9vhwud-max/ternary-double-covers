import Ternary.KolkwitziaLayerHeads

/-! Exchange the middle position pair and the outer head. -/
namespace Ternary.KolkwitziaBridge
open Cycle Lift
set_option maxHeartbeats 19400000
set_option maxRecDepth 19406

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry
open KolkwitziaRecord
open KolkwitziaLayer

theorem forward_swap (x : List α) (y : List γ) (g : α → γ → γ → Nat) :
    total x (fun i => forward (g i) y)=forward (fun b c => total x (fun i => g i b c)) y := by
  induction y with
  | nil => simp [forward,total_const]
  | cons b y ih => rw [forward]; simp only [forward,total_plus,ih,transpose x y]

end Ternary.KolkwitziaBridge
