import Ternary.UplandEscape

namespace Ternary.Vireo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d a z t : Nat} {L R : List (Box d)} {b e : Box d}
  {I J : List (Fin d)} {c v : Window d} {f h g : Weight d}

/-! The square estimate for a window-dependent score. -/

section
/-- Only the support of the local score must pay for the second walk. -/
def fired (f : Weight d) (v : Window d) := if f v=0 then 0 else 1

theorem support_gap (f : Weight d) (v w : Window d) :
    2*f v * f w ≤ (f v)^2*fired f w + fired f v*(f w)^2 := by
  by_cases h : f v=0
  · simp [h,fired]
  by_cases g : f w=0
  · simp [g,fired]
  simpa [fired,h,g] using square_gap (f v) (f w)

private theorem envelope (a : Nat) (hj : J ⊆ I) {v : Window d} (hv : shares I c v)
    (hb : vol v b=1) (f : Weight d) :
    2*(f v * echo a b J f v) ≤
      (f v)^2*echo a b J (fired f) v +
        fired f v*echo a b J (fun w => (f w)^2) v := by
  have hh := echo_le a hj hv hb (fun w _ _ => support_gap f v w)
  simp only [echo,shake_add,shake_mul] at hh ⊢
  rwa [Nat.mul_assoc 2] at hh

theorem reflected (P Q a : Nat) (c : Window d) (b : Box d) (hj : J ⊆ I) (f : Weight d) :
    onBox P Q I c b (fun v => (shake a b J f v)^2) ≤
    onBox P Q I c b (fun v => fired f v * echo a b J (fun w => (f w)^2) v) := by
  have hh := onBox_le P Q I c b (fun v hv hb => envelope a hj hv hb f)
  rw [onBox_mul,onBox_plus,echo_swap a P Q c b hj,echo_swap a P Q c b hj,echo_swap a P Q c b hj] at hh
  have hr := echo_swap a P Q c b hj (fired f) (fun v => (f v)^2)
  have he := show (fun v => shake a b J (fun w => (f w)^2) v * shake a b J (fired f) v) =
      fun v => shake a b J (fired f) v * shake a b J (fun w => (f w)^2) v from
    funext (fun _ => Nat.mul_comm _ _)
  rw [he] at hh
  rw [hr]
  simp only [Nat.pow_two] at hh ⊢
  omega


private theorem hub (a r : Nat) : ((a+1)^r)^2 = cubeMass a^r := by
  unfold cubeMass; rw [← Nat.pow_mul,Nat.mul_comm r,Nat.pow_mul]

theorem below_mean (P Q a z : Nat) (c : Window d) (b : Box d) (hj : J⊆I)
    (f : Weight d) :
    2 * z * cubeMass a^J.length * onBox P Q I c b f ≤
      (z)^2 * cubeMass a^J.length * onBox P Q I c b (fun _ => 1) +
        onBox P Q I c b (fun v => (shake a b J f v)^2) := by
  let y := z * (a+1)^J.length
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
end

/-! One score and its partner may be chosen after looking at the entire list. -/

section
/-- A window score assigned to one occurrence, supported only where
that occurrence has a sufficiently distant partner. -/
def Offered (L : List (Box d)) (a z : Nat) (J : List (Fin d))
    (b : Box d) (v : Window d) (t : Nat) :=
  vol v b=1 ∧ ∃ e∈units L v, fogMass a^J.length * t^2 ≤ z^2 * gain a b e J

theorem rate (h : 0<t → Offered L a z J b v t) :
    fogMass a^J.length * t^2 ≤
      z^2 * total L (fun e => gain a b e J * mark e v) := by
  by_cases ht : 0<t
  · obtain ⟨_,e,he,hc⟩ := h ht
    have hp := total_at (fun e => gain a b e J*mark e v) (List.mem_filter.mp he).1
    have hv := of_decide_eq_true (List.mem_filter.mp he).2
    simp only [mark,hv,ite_true,Nat.mul_one] at hp
    exact Nat.le_trans hc (Nat.mul_le_mul_left _ hp)
  simp [show t=0 by omega]

theorem compare_bill {a : Nat} (ha : 1≤a) (h : Uniform L I c J) (hj : J⊆I) (hn : J.Nodup)
    {v : Window d} (hv : shares I c v) (hb : b∈L) (vb : vol v b=1)
    (paid : ∀ w, 0<f w → Offered L a z J b w (f w)) :
    fogMass a^J.length * echo a b J (fun w => (f w)^2) v ≤
      z^2 * (cubeMass a^J.length * fog a J (countAt L) v) := by
  have he := echo_le a hj hv vb (fun w _ _ => rate (paid w))
  have hp := total_le L _ _ (fun e he => reflect_mark ha h hj hn hv (recorded hb vb) he)
  rw [total_scale] at hp
  have hs : countAt L = fun w => total L (fun e => mark e w) := funext (fun w => (count_marks L w).symm)
  rw [hs,fog_total a J L mark]
  rw [echo_scale,echo_scale,echo_total a b J L (fun e w => gain a b e J*mark e w)] at he
  simp only [echo_scale] at he
  exact Nat.le_trans he (Nat.mul_le_mul_left _ hp)


theorem ticket (P Q : Nat) {a : Nat} (ha : 1≤a) (h : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) (hb : b∈L) (hz : 0<z)
    (paid : ∀ w, 0<f w → Offered L a z J b w (f w)) :
    (2*fogMass a^J.length) * onBox P Q I c b f ≤
      (z*fogMass a^J.length)*onBox P Q I c b (fun _ => 1) +
        z * onBox P Q I c b (fun v => fired f v * fog a J (countAt L) v) := by
  let Z := (z)^2*cubeMass a^J.length
  have hh (v : Window d) (hv : shares I c v) (vb : vol v b = 1) :
      fogMass a^J.length*(fired f v*echo a b J (fun w => (f w)^2) v) ≤
      Z*(fired f v*fog a J (countAt L) v) := by
    have := Nat.mul_le_mul_left (fired f v) (compare_bill ha h hj hn hv hb vb paid)
    unfold Z; grind
  have hx := onBox_le P Q I c b hh
  rw [onBox_mul,onBox_mul] at hx
  have hu := Nat.le_trans (below_mean P Q a z c b hj f)
    (Nat.add_le_add_left (reflected P Q a c b hj f) _)
  have ht := Nat.mul_le_mul_left (fogMass a^J.length) hu
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < z*cubeMass a^J.length from Nat.mul_pos hz (Nat.pow_pos (cube_pos a)))
  unfold Z at hx
  grind
end

end Ternary.Vireo
