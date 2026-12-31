import Ternary.ReefWindowAccount

/-! Applying the price inequalities to a realized double cover. -/
namespace Ternary.ReefWindow
open Cycle Lift
set_option maxHeartbeats 9920000
set_option maxRecDepth 9926

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
def Window (G L m j n : Nat) :=
  ∃ e, Realized n (2^n+e) ∧ Account G L m j n e

theorem move (u : Yield G L d) (w : Window G L m j n) :
    Window G L m (j+1) (n+d) := by
  obtain ⟨r,b,h,s,l⟩ := u
  obtain ⟨e,a,t⟩ := w
  obtain ⟨c,v,q⟩ := Wrenlet.update h a
  exact ⟨_,q,update s l v t⟩

theorem finish (p : 0<L) (w : Window G L m m n) :
    ∃ e, Realized n (2^n+e) ∧ G*e≤4*2^n := by
  obtain ⟨e,a,u⟩ := w
  refine ⟨e,a,?_⟩
  rcases u with u|u
  · exact u
  have h : L*G*e=0 := by omega
  rw [Nat.mul_assoc] at h
  have z : G*e=0 := (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt p)
  rw [z]
  exact Nat.zero_le _

end Ternary.ReefWindow
