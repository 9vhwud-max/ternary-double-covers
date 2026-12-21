import Ternary.RingBar

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}

def Chart15 (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (Z : Fin 5 → Fin 3 → Window d) := ∀ r, Bar x b c (rot f r) (Z r)

theorem get15 (w : Wheel L x b f) (c : Box d) : ∃ Z, Chart15 x b c f Z := by
  have m (r : Fin 5) (a : Fin 3) := draw (w.spin r) c (stripe a)
  exact ⟨fun r a => (m r a).choose,fun r a => (m r a).choose_spec⟩

private theorem shifts : ∀ r s : Fin 5, ∀ a z : Fin 3,
    stripe a 0 = stripe z (r+0-s) → stripe a 1 = stripe z (r+1-s) →
    stripe a 2 = stripe z (r+2-s) → stripe a 3 = stripe z (r+3-s) →
    stripe a 4 = stripe z (r+4-s) → r=s ∧ a=z := by decide +kernel

theorem disjoint15 {Z : Fin 5 → Fin 3 → Window d}
    (h : Peak L x b c) (w : Wheel L x b f) (j : Chart15 x b c f Z)
    (r s : Fin 5) (a z : Fin 3) (e : Z r a = Z s z) : r=s ∧ a=z := by
  have eq (i : Fin 5) : stripe a i = stripe z (r+i-s) := by
    have l := (j r a).1 i
    have m := (j s z).1 (r+i-s)
    unfold rot at l m
    rw [show s + (r+i-s) = r+i from (by decide +kernel : ∀ p q : Fin 5, p+(q-p)=q) _ _] at m
    rw [e,m] at l
    exact letter_inj h (w.gold _) _ _ l.symm
  exact shifts _ _ _ _ (eq 0) (eq 1) (eq 2) (eq 3) (eq 4)

set_option maxHeartbeats 1200000 in
private theorem fiveRates (W H A B : Fin 5 → Nat)
    (q : ∀ i, H i ≤ B i ∧ 2*H i + A (i+3) + A (i+4) ≤ B i + 1)
    (z : ∀ i, W i ≤ H i + H (i+3) + A i)
    (one : ∀ i, W i ≤ 1) : sumI W ≤ 2 + sumI B := by
  have r0 : H 0 ≤ B 0 ∧ 2*H 0 + A 3 + A 4 ≤ B 0 + 1 := q 0
  have s0 : W 0 ≤ H 0 + H 3 + A 0 := z 0
  have t0 := one 0
  have r1 : H 1 ≤ B 1 ∧ 2*H 1 + A 4 + A 0 ≤ B 1 + 1 := q 1
  have s1 : W 1 ≤ H 1 + H 4 + A 1 := z 1
  have t1 := one 1
  have r2 : H 2 ≤ B 2 ∧ 2*H 2 + A 0 + A 1 ≤ B 2 + 1 := q 2
  have s2 : W 2 ≤ H 2 + H 0 + A 2 := z 2
  have t2 := one 2
  have r3 : H 3 ≤ B 3 ∧ 2*H 3 + A 1 + A 2 ≤ B 3 + 1 := q 3
  have s3 : W 3 ≤ H 3 + H 1 + A 3 := z 3
  have t3 := one 3
  have r4 : H 4 ≤ B 4 ∧ 2*H 4 + A 2 + A 3 ≤ B 4 + 1 := q 4
  have s4 : W 4 ≤ H 4 + H 2 + A 4 := z 4
  have t4 := one 4
  change W 0+(W 1+(W 2+(W 3+(W 4+0)))) ≤ 2+(B 0+(B 1+(B 2+(B 3+(B 4+0)))))
  omega

noncomputable def wideCount (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  sumI fun i => flag (WideAt L x b c (rot f i))

theorem fifteen {Z : Fin 5 → Fin 3 → Window d}
    (h : Peak L x b c) (w : Wheel L x b f) (j : Chart15 x b c f Z) :
    wideCount L x b c f ≤ 2 + sumI (fun i => onBar L (Z i)) := by
  apply fiveRates _ (fun i => flag (Leak L x b c (rot f i))) (fun i => flag (Clean L x b c (rot f i)))
  · intro i
    simpa only [rot_rot] using (j i).rate h (w.spin i)
  · intro i
    simpa only [rot_rot] using triage h (w.spin i)
  · exact fun i => tiny _

theorem fifteen3 {Z : Fin 5 → Fin 3 → Window d}
    (h : Peak L x b c) (w : Wheel L x b f) (j : Chart15 x b c f Z)
    (m : ∀ i, WideAt L x b c (rot f i)) : 3 ≤ sumI (fun i => onBar L (Z i)) := by
  have u := fifteen h w j
  have eq : wideCount L x b c f = 5 := by
    unfold wideCount; simp only [fun i => flagged (m i)];rfl
  omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
