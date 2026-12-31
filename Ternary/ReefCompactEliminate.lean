import Ternary.ReefCompactSelect

/-! Eliminating the height by a rational power comparison. -/
namespace Ternary.ReefCompact
open Cycle Lift
set_option maxHeartbeats 9960000
set_option maxRecDepth 9966

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
open ReefTest (base capital)
theorem eliminate (t : W^p≤A^q) (l : n≤C*W^h)
    (e₁ : A^h*e≤4*U) : n^p*e^q≤C^p*4^q*U^q := by
  calc
    _ ≤ C^p*(A^h)^q*e^q := Nat.mul_le_mul_right _ (power t l)
    _ = C^p*(A^h*e)^q := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ C^p*(4*U)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e₁ q)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]

def Envelope (p q C : Nat) :=
  ∀ n : Nat, ∃ e, Realized n (2^n+e) ∧ n^p*e^q≤C*(2^n)^q

theorem envelope (B : Portal k F A) (u : 2≤A) (v : k=2*A) (w : F≤k)
    (t : (base k F)^p≤A^q) :
    Envelope p q ((capital B*base k F)^p*4^q) := by
  intro n
  obtain ⟨h,⟨e,r,s⟩,l⟩ := select B u v w n
  exact ⟨e,r,eliminate t l s⟩

end Ternary.ReefCompact
