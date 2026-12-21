import Ternary.CylinderRank

namespace Ternary.Active.Refine.Foot.Offset.Free.Cylinder
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

/-- All tickets vanish even though there is an unpaid discharge at x. -/
def Hard (L : List (Box d)) (x : Window d) :=
  count L x = 2 ∧ deg L x = 5 ∧
    ∀ i, bit L x i ≠ 0 → ∀ a, 3 ≤ deg L (put x i (some a))

theorem no_return (r : Hard L x) : Cross.due L x = 16 := by
  obtain ⟨m,t,f⟩ := r
  have g (b : Box d) : Cross.get L b x = 0 := by
    have s (i) : bit L x i * Cross.ticket L b (Chart.flip b x i) = 0 := by
      by_cases h : bit L x i = 0
      · rw [h,Nat.zero_mul]
      have a : axis x i ≠ none := by
        intro q; obtain ⟨_,z,e⟩ := Orbit.cert h
        rw [←q,put_back] at z; contradiction
      have v : 3 ≤ deg L (Chart.flip b x i) := by
        unfold Chart.flip
        cases w : axis x i with
        | none => contradiction
        | some c => cases axis b i <;> exact f i h _
      simp [Cross.ticket,show deg L (Chart.flip b x i) ≠ 1 by omega,
        show deg L (Chart.flip b x i) ≠ 2 by omega]
    rw [Cross.get,funext s,sumI_zero]
  simp [Cross.due,Cross.takeIn,Cross.flow,g,t,m,total_const]

theorem propagate (cov : Double L) (h : Hard L x) (u : Cut) :
    Hard (extend L) (u,x) := by
  refine ⟨(mass_step _ _ _).trans h.1,(degree cov u x).trans h.2.1,?_⟩
  intro i p a
  cases i using Fin.cases with
  | zero =>
    have t := (Orbit.cert p).1
    erw [head_clear cov] at t; contradiction
  | succ i =>
    change 3 ≤ deg (extend L) (u,put x i (some a))
    rw [degree cov]
    exact h.2.2 i (by erw [bit_step] at p; exact p) a

set_option maxHeartbeats 2000000 in
private theorem rays (i : Fin 5) (a : Fin 3) :
    count Wheel.cover (Wheel.atCut i (some a)) = 2 ∧
    deg Wheel.cover (Wheel.atCut i (some a)) = if a = 0 then 5 else 3 := by
  have q : count Wheel.cover (Wheel.atCut i (some a)) = 2 := by
    rw [Wheel.hits]; revert i a; decide +kernel
  have b (j) : bit Wheel.cover (Wheel.atCut i (some a)) j =
      field Wheel.seed j (Wheel.atCut i (some a)) % 2 := by
    by_cases p : field Wheel.seed j (Wheel.atCut i (some a)) % 2 = 1
    · have t := (Wheel.service i j (some a)).mpr p
      have o := Wheel.aligned_line i (some a) j
      simp only [Wheel.atCut,put_twice] at o
      have z : count Wheel.cover (put (Wheel.atCut i (some a)) j none) = 0 := o t
      rw [p]; exact ite_eq_left ⟨t.1.1,z,by omega⟩
    simp only [bit,Wheel.bit,p,false_and,ite_false]; omega
  refine ⟨q,?_⟩
  rw [deg,funext b]
  clear b q; revert i a; decide +kernel

theorem hub : Hard Wheel.cover Wheel.origin := by
  have h := rays 0 0
  refine ⟨h.1,h.2,?_⟩
  intro i _ a
  change 3 ≤ deg Wheel.cover (Wheel.atCut i (some a))
  rw [(rays i a).2]; split <;> decide

noncomputable def toll (L : List (Box d)) (x : Window d) :=
  if Hard L x then 16 else 0

theorem hard_debt (r : Nat) : 16 * 4^r ≤ census 1 1 (toll (tower r)) := by
  induction r with
  | zero =>
    apply Nat.le_trans _ (point_lower _ Wheel.origin)
    change 16 ≤ toll Wheel.cover Wheel.origin
    rw [toll,ite_eq_left hub]; decide
  | succ r ih =>
    have q (x : Window (5+r)) (u : Cut) :
        toll (tower r) x ≤ toll (extend (tower r)) (u,x) := by
      unfold toll
      split
      · rename_i p; rw [ite_eq_left (propagate (cover r) p u)]; decide
      exact Nat.zero_le _
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 4]
    apply Nat.le_trans (Nat.mul_le_mul_left 4 ih)
    rw [←census_mul]
    change _ ≤ census (d:=5+r+1) 1 1 (toll (extend (tower r)))
    rw [census]
    apply census_mono; intro y
    have := q y none; have := q y (some 0); have := q y (some 1); have := q y (some 2)
    omega

theorem debt (r : Nat) : 16 * 4^r ≤ Cross.bill (tower r) := by
  apply Nat.le_trans (hard_debt r)
  apply census_mono; intro x
  unfold toll; split
  · rename_i h; exact Nat.le_of_eq (no_return h).symm
  exact Nat.zero_le _

end Ternary.Active.Refine.Foot.Offset.Free.Cylinder
