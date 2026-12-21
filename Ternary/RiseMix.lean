import Ternary.RiseGlobal
import Ternary.CrossHybrid

/-! Recovering a full extra completing box in the nine-dimensional mixed test. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Rise
open Lower Chart SupportCode Joint Boost Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Dual.Pair d)} {x : Window d}


variable {R : List (Box 9)} {B : List (Box 9)} {Q : List (Dual.Pair 9)}
  {A : Box 9 → Fin 9 → Window 9 → Nat}

private theorem good (r : Orbit.Legal R B A) (b : Box 9) :
    Orbit.Good A 8 b (Orbit.schedule (Orbit.span A b)) := by
  have t : ∀ q j : Fin 10, j.val ≤ q.val →
      Orbit.coeff 9 8 q.val * j.val ≤ Orbit.schedule q.val + 6*(j.val*j.val) := by decide
  have a := Nat.le_trans (Orbit.span_bound r b) (pairs_le b)
  intro j h
  exact t ⟨Orbit.span A b,Nat.lt_succ_of_le a⟩ ⟨j,by omega⟩ h

theorem mix (cov : Double R) (r : Orbit.Legal R B A) (s : Cross.Split R Q B A)
    (bad : R.length < 512) :
    384 * (512 - R.length) + 1203 ≤
      4 * (Q.length + total Q (slot R)) + total B (fun b => Orbit.schedule (Orbit.span A b)) := by
  have m := Cross.combined cov r s (H:=8) (g:=fun b => Orbit.schedule (Orbit.span A b))
    (fun b _ => good r b)
  have a := debt cov bad
  rw [show bump 9 = 404 by rfl] at a
  unfold Cross.budgetMix at m
  omega

theorem settle (cov : Double R) (r : Orbit.Legal R B A) (s : Cross.Split R Q B A)
    (room : 8*Q.length + 222*B.length ≤ 1586) :
    512 ≤ R.length := by
  apply Nat.le_of_not_lt; intro bad
  have a := mix cov r s bad
  have g : total B (fun b => Orbit.schedule (Orbit.span A b)) ≤ total B (fun _ => 222) := by
    apply total_le; intro b _; unfold Orbit.schedule; repeat' first | omega | split
  have t : total Q (slot R) ≤ total Q (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at g t; omega

theorem seven (cov : Double R) (r : Orbit.Legal R B A) (s : Cross.Split R Q B A)
    (p : Q.length ≤ 4) (k : B.length ≤ 7) :
    512 ≤ R.length := settle cov r s (by omega)

end Ternary.Active.Refine.Foot.Offset.Free.Rise
