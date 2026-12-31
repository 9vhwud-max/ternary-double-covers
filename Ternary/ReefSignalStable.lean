import Ternary.ReefPiecesCovers

/-! Once the target relative error holds, it is preserved. -/
namespace Ternary.ReefSignal
open Cycle Lift
set_option maxHeartbeats 9910000
set_option maxRecDepth 9916

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
theorem stable (s : G*b≤2*r) (a : G*e≤4*U) (v : c+r=T) :
    G*(c*e+b*U)≤4*(U*T) := by
  have l := Nat.mul_le_mul_left c a
  have h : G*b≤4*r := Nat.le_trans s (Nat.mul_le_mul_right _ (by decide : 2≤4))
  have t := Nat.mul_le_mul_right U h
  calc
    _ = c*(G*e)+G*b*U := by rw [Nat.mul_add]; ac_rfl
    _ ≤ c*(4*U)+4*r*U := Nat.add_le_add l t
    _ = _ := by rw [←v,Nat.mul_add U,Nat.mul_add 4]; ac_rfl

theorem drop (s : G*b≤2*r) (a : 4*U≤G*e) (v : c+r=T) :
    G*(c*e+b*U)+2*r*U≤T*(G*e) := by
  have l := Nat.mul_le_mul_left r a
  have h := Nat.mul_le_mul_right U s
  calc
    _ = c*(G*e)+(G*b*U+2*r*U) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ c*(G*e)+(2*r*U+2*r*U) := Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add h (Nat.le_refl _))
    _ = c*(G*e)+r*(4*U) := by rw [←Nat.two_mul (2*r*U)]; change _=c*(G*e)+r*((2*2)*U); ac_rfl
    _ ≤ c*(G*e)+r*(G*e) := Nat.add_le_add (Nat.le_refl _) l
    _ = _ := by rw [←v,Nat.add_mul]

end Ternary.ReefSignal
