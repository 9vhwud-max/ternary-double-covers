import Ternary.SereinWordInner

/-! Every nonzero label has a one-bit detector. -/
namespace Ternary.SereinWord
open Cycle Lift
set_option maxHeartbeats 11230000
set_option maxRecDepth 11236

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
theorem detector {x : G n} (h : x≠zeroG n) : ∃ y, dot x y=true := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    cases a : x.1 with
    | true => exact ⟨(true,zeroG n),by simp [dot,a,rightZero]⟩
    | false =>
      have v : x.2≠zeroG n := by
        intro e
        apply h
        change (x.1,x.2)=(false,zeroG n)
        rw [a,e]
      obtain ⟨y,b⟩ := ih v
      exact ⟨(false,y),by simp [dot,b]⟩

theorem self (x : G n) : op x x=zeroG n := by
  have e := Lapwing.undo (zeroG n) x
  rw [Lapwing.sym (zeroG n),Lapwing.nil_right] at e
  exact e

theorem cancel {x y : G n} : op x y=zeroG n ↔ x=y := by
  constructor
  · intro e
    have q := Lapwing.undo x y
    rw [e,Lapwing.sym (zeroG n),Lapwing.nil_right] at q
    exact q.symm
  rintro rfl
  exact self _

end Ternary.SereinWord
