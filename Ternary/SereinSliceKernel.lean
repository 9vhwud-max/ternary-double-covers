import Ternary.SereinSliceRows

/-! A finite weighted kernel formula over an arbitrary list. -/
namespace Ternary.SereinSlice
open Cycle Lift
set_option maxHeartbeats 11260000
set_option maxRecDepth 11266

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
theorem kernel (A : List α) (w : α → Nat) (f : α → G k → Bool)
    (z : ∀ a, f a (zeroG k)=false)
    (p : ∀ a x y, f a (op x y)=(f a x ^^ f a y))
    (u : ∀ b, b≠zeroG k →
      2*total A (fun a => w a*bit (f a b=false))=total A w) :
    2^k*total A (fun a => w a*bit (Vanish (f a)))=total A w := by
  let q := fun a b => w a*bit (f a b=false)
  have m (b : G k) : 2*total A (fun a => q a b)=total A w+total A w*bit (b=zeroG k) := by
    by_cases e : b=zeroG k
    · subst b
      simp [q,z,bit,Nat.two_mul]
    rw [no e,Nat.mul_zero,Nat.add_zero]
    exact u b e
  have r := SereinAngle.balance A (group k) w
    (fun a => 2^k*(w a*bit (Vanish (f a))))
    (fun b => total A w*bit (b=zeroG k)) q (fun a => one _ _ (p a)) m
  rw [total_scale,total_scale,delta,Nat.mul_one] at r
  exact r

end Ternary.SereinSlice
