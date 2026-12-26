import Ternary.PloverOrder

/-! A finite weighted excess bound on all unanimous pair directions. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

private theorem hub (a r : Nat) : ((a+1)^r)^2 = cubeMass a^r := by
  unfold cubeMass; rw [← Nat.pow_mul,Nat.mul_comm r,Nat.pow_mul]

theorem convexity (P Q a : Nat) (c : Window d) (b : Box d) (hj : J⊆I)
    (f : Weight d) :
    2 * scale a * cubeMass a^J.length * onBox P Q I c b f ≤
      (scale a)^2 * cubeMass a^J.length * onBox P Q I c b (fun _ => 1) +
        onBox P Q I c b (fun v => (shake a b J f v)^2) := by
  let y := scale a * (a+1)^J.length
  have he (v : Window d) (_ : shares I c v) (_ : vol v b=1) :
      (2*y) * shake a b J f v ≤ y^2*1 + (shake a b J f v)^2 := by
    rw [Nat.mul_one]; exact square_gap _ _
  have hh := onBox_le P Q I c b he
  rw [onBox_mul,shake_sum a P Q c b hj,onBox_plus,onBox_mul] at hh
  unfold y at hh
  rw [Nat.mul_pow,hub] at hh
  have hf := hub a J.length
  rw [←hf] at hh ⊢
  grind

theorem box_bill (P Q : Nat) {a : Nat} (ha : 1≤a) (h : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) (hb : b∈L) :
    (2*fogMass a^J.length) * onBox P Q I c b (profit a L J) ≤
      (scale a*fogMass a^J.length)*onBox P Q I c b (fun _ => 1) +
        scale a * onBox P Q I c b (fun v => lit L v * fog a J (countAt L) v) := by
  let z := (scale a)^2*cubeMass a^J.length
  have hh (v : Window d) (hv : shares I c v) (vb : vol v b = 1) :
      fogMass a^J.length*(lit L v*echo a b J (fun w => (profit a L J w)^2) v) ≤
      z*(lit L v*fog a J (countAt L) v) := by
    have := Nat.mul_le_mul_left (lit L v) (comparison ha h hj hn hv hb vb)
    unfold z; grind
  have hx := onBox_le P Q I c b hh
  rw [onBox_mul,onBox_mul] at hx
  have hu := Nat.le_trans (convexity P Q a c b hj (profit a L J))
    (Nat.add_le_add_left (reflection P Q a c b hj L) _)
  have ht := Nat.mul_le_mul_left (fogMass a^J.length) hu
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < scale a*cubeMass a^J.length from Nat.mul_pos (scale_pos ha) (Nat.pow_pos (cube_pos a)))
  unfold z at hx
  grind

theorem distance_budget (P Q : Nat) {a : Nat} (ha : 1≤a) (h : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) :
    2*panel P Q I c (fun v => profit a L J v * countAt L v) ≤
      3*scale a * panel P Q I c (countAt L) := by
  let f := fog a J (countAt L)
  have he (v : Window d) (_ : shares I c v) :
      (lit L v * f v) * countAt L v ≤ 2 * f v := by
    unfold lit
    split
    · next hh => rw [hh]; grind
    · simp
  have hh := panel_le P Q I c he
  rw [panel_mul] at hh
  have hf := Nat.le_trans hh (Nat.mul_le_mul_left 2 (fog_bound ha P Q c hj (countAt L)))
  have hu := total_le L _ _ (fun _ hb => box_bill P Q ha h hj hn hb)
  rw [total_plus,total_scale,total_scale,total_scale,onBox_total P Q I c L (fun _ => profit a L J),
    onBox_total P Q I c L (fun _ _ => 1),onBox_total P Q I c L (fun _ v => lit L v*f v)] at hu
  simp only [total_const,Nat.one_mul] at hu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < fogMass a^J.length from Nat.pow_pos (fog_pos a))
  have ht := Nat.mul_le_mul_left (scale a) hf
  unfold f at ht hu
  unfold countAt at ht hu ⊢
  grind

end Ternary.Plover
