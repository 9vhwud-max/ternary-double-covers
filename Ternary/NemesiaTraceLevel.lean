import Ternary.NemesiaColumnLive

/-! Prescribe a count condition at every trit word. -/
namespace Ternary.NemesiaTrace
open Cycle Lift
set_option maxHeartbeats 20440000
set_option maxRecDepth 20446

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}

def level (P : Nat → Prop) : List (Col α) → List α → Prop
  | [],X => P X.length
  | q::Q,X => ∀ t, level P Q (X.filter (q t))

abbrev Grid (k : Nat) := level (α:=α) (fun m => m=k)
abbrev Odd := level (α:=α) (fun m => m%2=1)

theorem section_at (h : level P (q::Q) X) (t : Fin 3) :
    level P Q (X.filter (q t)) := by
  rw [level] at h
  exact h t

end Ternary.NemesiaTrace
