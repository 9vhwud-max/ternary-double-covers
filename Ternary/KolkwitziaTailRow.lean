import Ternary.KolkwitziaTailPoint

/-! Write the final two draws as an unrestricted binary row. -/
namespace Ternary.KolkwitziaTail
open Cycle Lift
set_option maxHeartbeats 19470000
set_option maxRecDepth 19476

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
open KolkwitziaBridge
open KolkwitziaSubset
open KolkwitziaSelect
open KolkwitziaSum
open KolkwitziaBound
open KolkwitziaCharge
open KolkwitziaPair

noncomputable def collect (X : List α) (k : Nat) (g : List (List α) → Nat)
    (x : List α) := total (sample k (sample 2 X))
      (fun A => forward (fun i j => g ([i,j]::A)) x)

theorem collect_one (X : List α) (P : List α → Prop) (f : InkAt α β) (x y : List α) :
    collect X 1 (leading P f x) y =
      total X (fun z => total X (receipt P f x y z)) := by
  rw [collect,sample_sum]
  simp only [sample_empty,total_cons,total_nil,Nat.add_zero]
  rw [double_draw]
  rfl

end Ternary.KolkwitziaTail
