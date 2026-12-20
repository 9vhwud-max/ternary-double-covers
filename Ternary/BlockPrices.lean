import Ternary.BlockStates
import Ternary.JointMask

namespace Ternary.Active.Refine.Cascade.Block
open Lower Chart Outer
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n} {i : Fin d} {x : Window d}
noncomputable section

theorem width (w : Five L) (A : Fin d → Prop) : Width L A 5 := by
  intro i _
  apply Nat.le_trans _ (w i)
  apply sumI_mono; intro j; unfold band; split <;> omega

def chosen (f : Fin n → Nat) (k : Fin n) :=
  if e : ∃ j, f j = 1 then if k = Classical.choose e then manyOn f else 0 else 0

theorem chosen_sum (L : List (Box d)) (c : Fin d → Fin n) (x) :
    sumI (fun i => chosen (sig L c x) i) = manyOn (sig L c x) := by
  let f := sig L c x
  by_cases p : ∃ j, f j = 1
  · have u (i) : chosen f i = manyOn f * (if i=Classical.choose p then 1 else 0) := by
      simp only [chosen,dite_eq_left p]
      split <;> simp
    change sumI (fun i => chosen f i) = manyOn f
    simp only [u,sumI_mul,sumI_delta,Nat.mul_one]
  have z (j) : f j = 0 := by
    have t : f j ≠ 1 := fun h => p ⟨j,h⟩
    have a : f j ≤ 1 := sig_le _ _ _ _
    omega
  have b : tally f = 0 := by unfold tally; rw [funext z,sumI_zero]
  change sumI (fun i => chosen f i) = manyOn f
  simp only [chosen,dite_eq_right p,sumI_zero,manyOn,b]; decide

theorem chosen_pair (L : List (Box d)) (c : Fin d → Fin n) (k : Fin n) (x)
    (p : chosen (sig L c x) k ≠ 0) :
    active L (piece c k) x = 1 ∧ active L (rest c k) x = 1 := by
  unfold chosen at p
  split at p
  · next e =>
    split at p
    · next q =>
      have a : sig L c x k = 1 := by rw [q]; exact Classical.choose_spec e
      have := away_eq (sig L c x) k
      have m : 2 ≤ tally (sig L c x) := by unfold manyOn at p; split at p <;> omega
      have o : Y L (rest c k) x = 0 := by rw [←away_off,other,ite_eq_right (by omega)]
      have := outside_odd (L:=L) (A:=rest c k) x
      exact ⟨a,by omega⟩
    contradiction
  contradiction

theorem together_price (cov : Double L) (w : Five L) (loc : LocalBits L c) (sp : Split L c) :
    622 * V L c manyOn ≤ 605 * N L c manyOn := by
  let f (k) (x) := chosen (sig L c x) k
  have p (k : Fin n) : 622*census 1 1 (f k) ≤ 605*subtotal (f k) (count L) := by
    apply joint cov (width w (piece c k)) (width w (rest c k))
    · intro a b m z
      exact ⟨fun h => z ((sp _ _ h).symm.trans m),fun h => z ((sp _ _ h).trans m)⟩
    · exact fun _ e => e
    · exact fun _ _ a u => by simp only [f,sig_move loc a.2.1 u]
    · exact fun _ _ a u => by simp only [f,sig_move loc a.2.1 u]
    · exact fun x a => (chosen_pair _ _ _ x a).1
    · exact fun x a => (chosen_pair _ _ _ x a).2
  have u := sumI_mono p
  simp only [subtotal,sumI_mul] at u
  rw [←census_sumI 1 1 f,←census_sumI 1 1 (fun k x => f k x * count L x)] at u
  simp only [f,Nat.mul_comm _ (count L _),sumI_mul,chosen_sum] at u
  simpa only [N,V,subtotal,Nat.mul_comm _ (count L _)] using u

theorem residual_price (cov : Double L) (w : Five L) (loc : LocalBits L c) (k : Fin n) :
    10 * V L c (residual k) ≤ 11 * N L c (residual k) := by
  apply Outer.local_five cov (width w (fun _ => True))
  · intro x _ z
    obtain ⟨j,_,p⟩ := starred cov z
    exact ⟨j,trivial,p⟩
  · intro i x p u; simp only [sig_move loc p.1.2.1 u]

theorem idle_price (cov : Double L) (c : Fin d → Fin n) :
    2 * V L c idle ≤ N L c idle := by
  unfold V N subtotal
  rw [←census_mul]
  apply census_mono
  intro x
  simp only [idle]
  split
  · next a =>
    have nz : count L x ≠ 0 := by
      intro z
      obtain ⟨i,_,q⟩ := starred cov z
      have b := sumI_ge (sig L c x) (c i)
      rw [(sig_off _ _ _ _).mpr ⟨i,rfl,q⟩] at b
      unfold tally at a; omega
    have b : count L x % 4 + 2*carry L x = 2 := carry_formula cov _
    omega
  simp

theorem small_price (cov : Double L) (loc : LocalBits L c) {k : Fin n}
    (small : Width L (piece c k) 4) :
    V L c (solo k) ≤ N L c (solo k) := by
  apply Outer.local_four cov small
  · intro x a
    have z := sig_le L c x k
    change sig L c x k = 1
    unfold solo at a; split at a <;> omega
  · intro i x p u; simp only [sig_move loc p.1.2.1 u]

theorem main_price (cov : Double L) (loc : LocalBits L c) {k : Fin n}
    (sz : size (rest c k) = 5) :
    39 * V L c (other k) ≤ 32 * N L c (other k) := by
  apply whole_cost cov (fun _ => Modular.five) sz
  · exact fun x => Nat.le_of_eq (away_off L c x k)
  · intro i a x u
    have t : c i = k := Classical.byContradiction a
    simp only [other,away_move loc k i t x u]

end
end Ternary.Active.Refine.Cascade.Block
