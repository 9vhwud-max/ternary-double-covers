import Ternary.HyacinthVertexObserved

/-! Extend additivity to the census of all mark windows. -/
namespace Ternary.HyacinthVertex
open Cycle Lift
set_option maxHeartbeats 18390000
set_option maxRecDepth 18396

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
theorem additive (g : Box n → Box n → Bool) (A : List (Box n)) : Additive (sample g A) := by
  intro c k f w
  unfold sample
  have z : ∀ x, site g A x (fun d => c*f d+k*w d) = c*site g A x f+k*site g A x w :=
    fun x => sum_test (units A x) (deg g (units A x)) c k f w
  simp only [z,census_add,census_mul]

end Ternary.HyacinthVertex
