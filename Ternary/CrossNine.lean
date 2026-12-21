import Ternary.CrossWitness
import Ternary.HighFinal

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

section nine
variable {R : List (Box 9)} {B : List (Box 9)} {D : List (Pair 9)}
  {A : Box 9 → Fin 9 → Window 9 → Nat}

private theorem good9 (r : Orbit.Legal R B A) (b : Box 9) :
    Orbit.Good A 8 b (Orbit.schedule (Orbit.span A b)) := by
  have t : ∀ q j : Fin 10, j.val ≤ q.val →
      Orbit.coeff 9 8 q.val * j.val ≤ Orbit.schedule q.val + 6*(j.val*j.val) := by decide
  have a := Nat.le_trans (Orbit.span_bound r b) (pairs_le b)
  intro j h
  exact t ⟨Orbit.span A b,Nat.lt_succ_of_le a⟩ ⟨j,by omega⟩ h

theorem nine (cov : Double R) (r : Orbit.Legal R B A) (s : Split R D B A)
    (bad : R.length < 512) :
    384 * (512 - R.length) + 1153 ≤
      4 * (D.length + total D (slot R)) + total B (fun b => Orbit.schedule (Orbit.span A b)) := by
  have m := required_mix cov r s (H:=8) (g:=fun b => Orbit.schedule (Orbit.span A b))
    (fun b _ => good9 r b) (by decide) bad
  unfold budgetMix at m
  omega

theorem six_boxes (cov : Double R) (r : Orbit.Legal R B A) (s : Split R D B A)
    (p : D.length ≤ 25) (k : B.length ≤ 6) :
    512 ≤ R.length := by
  apply Nat.le_of_not_lt; intro bad
  have a := nine cov r s bad
  have g : total B (fun b => Orbit.schedule (Orbit.span A b)) ≤ total B (fun _ => 222) := by
    apply total_le; intro b _; unfold Orbit.schedule; repeat' first | omega | split
  have t : total D (slot R) ≤ total D (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at g t; omega
end nine

/-- Direct gap in A >= 2B, in terms of the five-axis exterior reserve. -/
theorem five_gap (cov : Double L) (five : Five L) (idx : Index L C) :
    255 * (2 * total C (Free.volume L)) +
      6 * (15 * census 1 1 (RG.rest L) + 2 * Foot.Offset.surplus L +
        2 * subtotal (RG.rest L) (thinMass L)) <
      255 * credit L C + 138 * 4^d := by
  have := conservation cov idx
  have := High.conserved cov five
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Cross
