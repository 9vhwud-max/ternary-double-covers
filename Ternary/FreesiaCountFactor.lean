import Ternary.FreesiaMatchedAggregate

/-! Sample the first binary row after all other rows. -/
namespace Ternary.FreesiaCount
open Cycle Lift
set_option maxHeartbeats 17260000
set_option maxRecDepth 17266

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
open FreesiaVector
open FreesiaRecord
open FreesiaTwins
open FreesiaAttach
open FreesiaMatched
theorem double_draw (X : List α) (g : List α → Nat) :
    total (sample 2 X) g=total X (fun a => total X (fun b => g [a,b])) := by
  rw [sample_sum]
  simp only [sample_sum,sample_empty,total_cons,total_nil,Nat.add_zero]

theorem first_row (X : List α) (k : Nat) (P : List α → Prop) (f : InkAt α β) :
    cubes X (k+1) P f =
    total (sample k (sample 2 X)) (fun A =>
      total X (fun a => total X (price P f A a))) := by
  unfold cubes
  rw [sample_sum,transpose]
  exact equal_on _ (fun A _ => double_draw X (fun z => test (Aligned P f (z::A))))

end Ternary.FreesiaCount
