import Ternary.LapwingLight

/-! Binary dot products on the existing label words. -/
namespace Ternary.SereinWord
open Cycle Lift
set_option maxHeartbeats 11230000
set_option maxRecDepth 11236

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
def dot : {n : Nat} → G n → G n → Bool
  | 0,_,_ => false
  | _+1,x,y => (x.1 && y.1) ^^ dot x.2 y.2

theorem rightZero (x : G n) : dot x (zeroG n)=false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroG,dot,ih]

theorem comm (x y : G n) : dot x y=dot y x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,dot,Bool.and_comm,ih x.2 y.2]

theorem leftZero (x : G n) : dot (zeroG n) x=false := by
  rw [comm,rightZero]

theorem add (x y z : G n) : dot x (op y z)=(dot x y ^^ dot x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [op,dot,ih]
    exact (show ∀ a b c u v : Bool,
      ((a && (b ^^ c)) ^^ (u ^^ v))=(((a && b) ^^ u) ^^ ((a && c) ^^ v))
      by decide) _ _ _ _ _

theorem addLeft (x y z : G n) : dot (op x y) z=(dot x z ^^ dot y z) := by
  rw [comm,add,comm z x,comm z y]

end Ternary.SereinWord
