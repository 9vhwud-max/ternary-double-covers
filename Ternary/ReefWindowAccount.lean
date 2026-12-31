import Ternary.ReefSignalDrop

/-! Either reach the target or add one to a nonnegative running account. -/
namespace Ternary.ReefWindow
open Cycle Lift
set_option maxHeartbeats 9920000
set_option maxRecDepth 9926

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
def Account (G L m j n e : Nat) :=
  G*e≤4*2^n ∨ L*G*e+j*2^n≤m*2^n

theorem begin (u : G*e≤4*A*2^n) : Account G L (4*A*L) 0 n e := by
  right
  rw [Nat.zero_mul,Nat.add_zero]
  calc
    _ = L*(G*e) := Nat.mul_assoc _ _ _
    _ ≤ L*(4*A*2^n) := Nat.mul_le_mul_left _ u
    _ = _ := by ac_rfl

theorem update (s : G*b≤2*r) (l : 2^d≤2*L*r) (v : c+r=2^d)
    (u : Account G L m j n e) :
    Account G L m (j+1) (n+d) (c*e+b*2^n) := by
  unfold Account at *
  rw [Nat.pow_add]
  rcases u with a|a
  · exact .inl (ReefSignal.stable s a v)
  rcases ReefSignal.step (e:=e) (U:=2^n) s l v with q|⟨_,q⟩
  · exact .inl q
  right
  calc
    _ = (L*G*(c*e+b*2^n)+2^n*2^d)+2^d*(j*2^n) := by
      rw [Nat.succ_mul]; ac_rfl
    _ ≤ 2^d*(L*G*e)+2^d*(j*2^n) := Nat.add_le_add q (Nat.le_refl _)
    _ = 2^d*(L*G*e+j*2^n) := (Nat.mul_add _ _ _).symm
    _ ≤ 2^d*(m*2^n) := Nat.mul_le_mul_left _ a
    _ = _ := by ac_rfl

end Ternary.ReefWindow
