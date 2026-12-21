import Ternary.OrbitPure

/-! Simultaneous thresholds on the number of completing values. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {L : List (Box 9)} {i j : Fin 9} {x : Window 9} {b : Box 9}
  {B : List (Box 9)} {A : Box 9 → Fin 9 → Window 9 → Nat}

def schedule (q : Nat) :=
  if q ≤ 1 then 43 else if q ≤ 2 then 80 else if q ≤ 3 then 111 else if q ≤ 4 then 136
  else if q ≤ 5 then 155 else if q ≤ 6 then 170 else if q ≤ 7 then 186 else if q ≤ 8 then 204
  else 222

private theorem table (q j : Nat) (e : q ≤ 9) (f : j ≤ q) :
    coeff 9 8 q * j ≤ schedule q + 6*(j*j) := by
  have z : ∀ q j : Fin 10, j.val ≤ q.val →
      coeff 9 8 q.val * j.val ≤ schedule q.val + 6*(j.val*j.val) := by decide
  exact z ⟨q,by omega⟩ ⟨j,by omega⟩ f

theorem quoted (r : Tri L B A) (b : Box 9) :
    Good A 8 b (schedule (span A b)) :=
  fun _ h => table _ _ (Nat.le_trans (span_bound r.toLegal b) (pairs_le b)) h

theorem scarcity (cov : Double L) (r : Tri L B A) (v : L.length < 512) :
    7 ≤ B.length ∧ ((∀ b ∈ B, span A b ≤ 4) → 12 ≤ B.length) ∧
      ((∀ b ∈ B, span A b ≤ 2) → 20 ≤ B.length) ∧
      ((∀ b ∈ B, span A b ≤ 1) → 36 ≤ B.length) := by
  have p := pure_needed cov r (g:=fun b => schedule (span A b)) (fun b _ => quoted r b) v
  have f (n : Nat) (m : ∀ b ∈ B, schedule (span A b) ≤ n) : 1536 ≤ n*B.length := by
    have a := total_le B (fun b => schedule (span A b)) (fun _ => n) m
    rw [total_const] at a; omega
  refine ⟨?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := f 222 (by intro b _; unfold schedule; repeat' first | omega | split)
    omega
  · have := f 136 (by intro b m; have := h b m; unfold schedule; repeat' first | omega | split)
    omega
  · have := f 80 (by intro b m; have := h b m; unfold schedule; repeat' first | omega | split)
    omega
  have := f 43 (by intro b m; have := h b m; unfold schedule; repeat' first | omega | split)
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
