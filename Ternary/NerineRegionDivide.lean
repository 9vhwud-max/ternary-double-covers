import Ternary.NerineRegionCommute

/-! The two answers partition the restricted occurrences. -/
namespace Ternary.NerineRegion
open Cycle Lift
set_option maxHeartbeats 20860000
set_option maxRecDepth 20866

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
theorem divide (X : List α) (P : List (α → Bool)) (q : α → Bool) :
    (keep (X.filter q) P).length+(keep (X.filter (fun x => !q x)) P).length =
    (keep X P).length := by
  rw [commute,commute]
  simpa only [List.length_append] using (List.filter_append_perm q (keep X P)).length_eq

end Ternary.NerineRegion
