import Ternary.MaskCriterionSingle

/-! No other occurrences pay any edge cost. -/
namespace Ternary.MaskCriterion
open Cycle Lift
set_option maxHeartbeats 9100000
set_option maxRecDepth 9106

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
open TagLift (bonus)
open MaskEdge (Low credit quiet lowCount blank cost)
theorem none {α : Type} (K : List α) (f : α → Nat) (p : ∀ i, f i=0) : gather K f=0 := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    change f a+gather K f=0
    rw [p,ih]

theorem positive {L : List (Box d)} {e : Colors d} {c : Box d}
    (z : 0<burden L e c) : ¬Low e c ∧ ∃ i, Single e c i := by
  apply Classical.byContradiction
  intro h
  have u (y : Bits d) (i : Fin d) : fee L e y i c=0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_gt
    intro a
    exact h ⟨(locate a).1,i,(locate a).2⟩
  have v : (fun y => gather (List.finRange d) (fun i => fee L e y i c))=fun _ => 0 :=
    funext fun y => MaskCriterion.none _ _ (u y)
  simp [burden,v,Marshjay.const] at z

theorem harmless (L : List (Box d)) {e : Colors d} {c : Box d}
    (k : Low e c) : burden L e c=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_not_gt fun z => (positive z).1 k)

end Ternary.MaskCriterion
