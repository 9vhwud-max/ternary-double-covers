import Ternary.KolkwitziaBridgeCount

/-! Keep only successful positions without forgetting their multiplicity. -/
namespace Ternary.KolkwitziaSubset
open Cycle Lift
set_option maxHeartbeats 19410000
set_option maxRecDepth 19416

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

theorem count_filter (x : List α) (V : α → Prop) [DecidablePred V] :
    total x (fun a => test (V a))=(x.filter (fun a => decide (V a))).length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [total_cons,ih,List.filter_cons]
    by_cases h : V a
    · rw [yes h]; simp [h,Nat.add_comm]
    · rw [no h]; simp [h]

theorem filter_total (x : List α) (b : α → Bool) (f : α → Nat) :
    total (x.filter b) f ≤ total x f := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons a x ih =>
    rw [List.filter_cons,total_cons]
    split
    · rw [total_cons]
      exact Nat.add_le_add_left ih _
    · omega

end Ternary.KolkwitziaSubset
