import Ternary.OleariaFaceAll

/-! A pointwise inequality on sublists implies the cube inequality. -/
namespace Ternary.OleariaFace
open Cycle Lift
set_option maxHeartbeats 21390000
set_option maxRecDepth 21396

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}

theorem compare (e : ∀ S, S.Sublist P → f S≤g S) : face P f≤face P g := by
  induction P generalizing f g with
  | nil => exact e [] (.refl _)
  | cons p P ih =>
    rw [recurse,recurse]
    exact Nat.add_le_add (ih (fun S t => e S (t.cons p)))
      (ih (fun S t => e _ (t.cons_cons p)))

theorem agree (e : ∀ S, S.Sublist P → f S=g S) : face P f=face P g :=
  Nat.le_antisymm (compare (fun S t => Nat.le_of_eq (e S t)))
    (compare (fun S t => Nat.le_of_eq (e S t).symm))

end Ternary.OleariaFace
