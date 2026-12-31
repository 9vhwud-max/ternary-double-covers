import Ternary.ReefSignalStable

/-! A uniform drop in the scaled excess above target. -/
namespace Ternary.ReefSignal
open Cycle Lift
set_option maxHeartbeats 9910000
set_option maxRecDepth 9916

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
theorem rate (s : G*b≤2*r) (l : T≤2*L*r)
    (a : 4*U≤G*e) (v : c+r=T) :
    L*G*(c*e+b*U)+U*T≤T*(L*G*e) := by
  have q := Nat.mul_le_mul_left L (drop s a v)
  have g := Nat.mul_le_mul_left U l
  calc
    _ ≤ L*G*(c*e+b*U)+U*(2*L*r) := Nat.add_le_add (Nat.le_refl _) g
    _ = L*(G*(c*e+b*U)+2*r*U) := by rw [Nat.mul_add L]; ac_rfl
    _ ≤ L*(T*(G*e)) := q
    _ = _ := by ac_rfl

theorem step (s : G*b≤2*r) (l : T≤2*L*r) (v : c+r=T) :
    G*(c*e+b*U)≤4*(U*T) ∨
      (4*U≤G*e ∧ L*G*(c*e+b*U)+U*T≤T*(L*G*e)) := by
  rcases Nat.le_total (G*e) (4*U) with a|a
  · exact .inl (stable s a v)
  exact .inr ⟨a,rate s l a v⟩

end Ternary.ReefSignal
