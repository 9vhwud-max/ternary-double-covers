import Ternary.OleariaExtendLeave

/-! Place a skipped test at the start of the unused group. -/
namespace Ternary.OleariaSkip
open Cycle Lift
set_option maxHeartbeats 21360000
set_option maxRecDepth 21366

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
open OleariaFull
open OleariaTrigger
open OleariaShift
open OleariaLimit
open OleariaExtend
theorem move (h : Roof u a X (p::P) R) : Roof u a X P (p::R) := by
  intro S t J s
  rcases List.sublist_cons_iff.mp s with e | ⟨L,rfl,e⟩
  · exact h S (t.cons p) J e
  rw [slide]
  exact h _ (t.cons_cons p) L e

end Ternary.OleariaSkip
