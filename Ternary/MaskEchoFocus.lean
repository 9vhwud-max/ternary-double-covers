import Ternary.MaskValueAccount

/-! Only one axis can charge a given box. -/
namespace Ternary.MaskEcho
open Cycle Lift
set_option maxHeartbeats 9120000
set_option maxRecDepth 9126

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
open MaskCriterion (Single)
theorem gather_one {α : Type} {K : List α} {i : α} (n : K.Nodup) (m : i∈K)
    (f : α → Nat) (p : ∀ j, j≠i → f j=0) : gather K f=f i := by
  induction K with
  | nil => simp at m
  | cons a K ih =>
    obtain ⟨k,t⟩ := List.nodup_cons.mp n
    change f a+gather K f=f i
    by_cases h : a=i
    · subst a
      have z := MaskWeight.increase K f (fun _ => 0) (by
        intro j r
        rw [p j (by intro e; subst j; exact k r)]
        exact Nat.le_refl _)
      rw [MaskCriterion.none K _ (fun _ => rfl)] at z
      omega
    rw [p a h,Nat.zero_add]
    exact ih t ((List.mem_cons.mp m).resolve_left (Ne.symm h))

theorem focus (L : List (Box d)) {e : Colors d} {i : Fin d} {c : Box d}
    (a : Single e c i) :
    burden L e c=area (fun y => fee L e y i c) := by
  apply congrArg area
  funext y
  apply gather_one (List.nodup_finRange _) (List.mem_finRange i)
  intro j n
  apply Nat.eq_zero_of_le_zero; apply Nat.le_of_not_gt
  intro z
  exact n (a.2 j (MaskCriterion.locate z).2.1)

end Ternary.MaskEcho
