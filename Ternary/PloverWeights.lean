import Ternary.PloverPanel

/-! Algebra of sums restricted to a panel. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

variable (P Q : Nat) (I : List (Fin d)) (c : Window d) (b : Box d)

theorem panel_plus (f g : Weight d) :
    panel P Q I c (fun v => f v + g v) = panel P Q I c f + panel P Q I c g := by
  simp only [panel,Nat.mul_add,census_add]

theorem panel_mul (k : Nat) (f : Weight d) :
    panel P Q I c (fun v => k*f v) = k*panel P Q I c f := by
  unfold panel
  rw [← census_mul]; apply congrArg; funext v; grind

theorem panel_le {f g : Weight d} (h : ∀ v, shares I c v → f v ≤ g v) :
    panel P Q I c f ≤ panel P Q I c g := by
  apply census_mono
  intro v
  unfold gate; split
  · exact Nat.mul_le_mul_left _ (h v (by assumption))
  · simp

theorem onBox_plus (f g : Weight d) :
    onBox P Q I c b (fun v => f v + g v) = onBox P Q I c b f + onBox P Q I c b g := by
  simp only [onBox,Nat.mul_add,walk_add]

theorem onBox_mul (k : Nat) (f : Weight d) :
    onBox P Q I c b (fun v => k*f v) = k*onBox P Q I c b f := by
  unfold onBox
  rw [← walk_mul]; apply congrArg; funext v; grind

theorem onBox_le {f g : Weight d} (h : ∀ v, shares I c v → vol v b = 1 → f v ≤ g v) :
    onBox P Q I c b f ≤ onBox P Q I c b g := by
  apply walk_mono
  intro v hv
  unfold gate; split
  · exact Nat.mul_le_mul_left _ (h v (by assumption) hv)
  · simp

theorem onBox_flip {i : Fin d} (hi : i ∈ I) (f : Weight d) :
    onBox P Q I c b (fun v => f (flip b v i)) = onBox P Q I c b f := by
  unfold onBox
  simpa only [gate_flip c b hi] using walk_flip P Q b i (fun v => gate I c v*f v)

theorem onBox_total (L : List (Box d)) (f : Box d → Weight d) :
    total L (fun b => onBox P Q I c b (f b)) =
      panel P Q I c (fun v => total (units L v) (fun b => f b v)) := by
  unfold onBox panel
  rw [walk_total P Q L (fun b v => gate I c v*f b v)]
  simp only [total_scale]

end Ternary.Plover
