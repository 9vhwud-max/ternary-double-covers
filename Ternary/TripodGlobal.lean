import Ternary.Tripod

/-! Remove high multiplicities globally *before* splitting into islands.
The loss of holes is charged at one half per high incidence. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {M : Fin d → Window d → Nat}

private theorem whole (h : Double L) : ∃ M, Runs L (fun _ => 1) M := by
  let F (i : Fin d) (x : Window d) :=
    if p : count L x = 0 then (if i = Classical.choose (live_at h p) then 1 else 0) else 0
  refine ⟨F,fun _ => Nat.le_refl _,?_,?_⟩
  · intro x; by_cases e : count L x = 0 <;> simp [F,e,sumI_delta,sumI_zero,emptyAt]
  intro i x m
  refine ⟨?_,fun _ => rfl⟩
  unfold F at m
  split at m
  · rename_i p
    split at m
    · rename_i eq
      rw [eq]; exact Classical.choose_spec (live_at h p)
    contradiction
  contradiction

theorem degree_crowd (h : Double L) (r : Runs L K M) (x) : degree M x ≤ crowd L x := by
  apply sumI_mono
  intro i
  by_cases m : allAt i (M i) x = 0
  · omega
  simpa [vote,(r.line i x m).1] using
    (show allAt i (M i) x ≤ 1 from r.unit h i x)

theorem retain (h : Double L) (r : Runs L K M) :
    ∃ J F, Runs L J F ∧ (∀ x, J x = 1 → count L x = 0 ∨ count L x = 2) ∧
      2*census 1 1 K + 2*subtotal J (count L) + 2*subtotal (large L K) (count L) ≤
      2*census 1 1 J + 2*subtotal K (count L) + subtotal (large L K) (fun x => crowd L x + 2) := by
  let W := large L K
  have inside (x) (nz : W x ≠ 0) : W x = K x ∧ count L x ≠ 0 := by
    unfold W large at *
    split at nz
    · rename_i g; rw [ite_eq_left g]; omega
    contradiction
  have twice := paired h r
  let J := trim L K M W
  obtain ⟨sub,kept⟩ := trim_runs h r W
  have plus (v) : J v + W v ≤ K v := by
    by_cases w : W v = 0
    · simpa only [w,Nat.add_zero] using sub v
    obtain ⟨u,k⟩ := inside v w
    have j0 : J v = 0 := by simp [J,trim,k,w]
    simp [j0,u]
  have cost (v) : J v*count L v + W v*count L v ≤ K v*count L v := by
    rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ (plus v)
  have size (v) : 2*K v ≤ 2*J v + 2*W v +
      sumI (fun i => M i v * allAt i W v) := by
    by_cases z : count L v = 0
    · have u := r.mark v
      simp only [emptyAt,z,ite_true,Nat.mul_one] at u
      have w : W v = 0 := Classical.byContradiction fun e => (inside v e).2 z
      simp only [J,trim,z,ite_true,w,Nat.mul_zero,Nat.add_zero,←sumI_mul,←sumI_add]
      rw [←u,←sumI_mul]
      apply sumI_mono
      intro i
      by_cases m : M i v = 0
      · simp [m]
      rcases twice i v m with e|e
      · change allAt i W v = 0 at e
        simp [remaining,e]
      have t := Nat.mul_le_mul_left (M i v) e
      change 2 ≤ allAt i W v at e
      change M i v * 2 ≤ M i v * allAt i W v at t
      omega
    by_cases e : W v = 0
    · simp [J,trim,z,e]
    have := (inside v e).1; omega
  have send : census 1 1 (fun v => sumI (fun i => M i v * allAt i W v)) =
      subtotal W (degree M) := by
    rw [census_sumI 1 1 (fun i v => M i v * allAt i W v)]
    simp only [line_swap _ _ W,subtotal,degree,←sumI_mul]
    exact (census_sumI 1 1 (fun i v => W v * allAt i (M i) v)).symm
  have hi := census_mono 1 1 size
  have lo := census_mono 1 1 cost
  rw [census_mul,census_add,census_add,census_mul,census_mul,send] at hi
  rw [census_add] at lo
  have top : subtotal W (degree M) + 2*census 1 1 W ≤ subtotal W (fun x => crowd L x + 2) := by
    unfold subtotal; rw [←census_mul,←census_add]
    apply census_mono; intro x
    rw [Nat.mul_add,Nat.mul_comm 2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (degree_crowd h r x)) _
  refine ⟨J,_,kept,?_,?_⟩
  · intro v p
    have e : count L v % 4 + 2*carry L v = 2 := carry_formula h v
    by_cases z : 4 ≤ count L v
    · have t : count L v ≠ 0 := by omega
      have k : K v = 1 := by have : J v ≤ K v := sub v; have := r.binary v; omega
      simp [J,trim,t,W,large,z,k] at p
    omega
  change 2*census 1 1 K + 2*subtotal J (count L) + 2*subtotal W (count L) ≤
    2*census 1 1 J + 2*subtotal K (count L) + subtotal W (fun x => crowd L x + 2)
  unfold subtotal at *
  omega

def heavyMass (L : List (Box d)) := subtotal (large L (fun _ => 1)) (count L)
noncomputable def heavyLoad (L : List (Box d)) :=
  subtotal (large L (fun _ => 1)) (fun x => crowd L x + 2)

theorem load_ok (w : ∀ i, sumI (component L i) ≤ 6) : heavyLoad L ≤ 2*heavyMass L := by
  have low (x) : crowd L x ≤ 6 := by
    by_cases u : ∃ i, serves L i x
    · obtain ⟨i,hi⟩ := u
      apply Nat.le_trans _ (w i)
      apply sumI_mono; intro j
      by_cases hj : serves L j x
      · simp [vote,hj,component,linked hi hj]
      simp [vote,hj]
    have none (j) : ¬serves L j x := fun t => u ⟨j,t⟩
    have zero : vote L x = fun _ => 0 := by funext j; simp [vote,none]
    simp [crowd,zero,sumI_zero]
  unfold heavyMass heavyLoad subtotal
  rw [←census_mul]; apply census_mono
  intro x; have := low x
  unfold large; split <;> simp <;> omega

def gain (M : Fin d → Window d → Nat) (i : Fin d) (x : Window d) :=
  (breadth M i x - 4) * rich M i x

theorem pressure_gain (h : Double L) (r : Runs L K M) :
    6*subtotal K (emptyAt L) ≤
      sumI (fun i => census 1 1 (gain M i)) + 6*subtotal K (occupied L) := by
  have f (i) (x) : M i x * breadth M i x ≤ 4*M i x + gain M i x := by
    rw [Nat.mul_comm]
    unfold gain rich
    split
    · rw [←Nat.add_mul,show 4 + (breadth M i x - 4) = breadth M i x by omega]
      exact Nat.le_refl _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show breadth M i x ≤ 4 by omega))
      (Nat.le_add_right _ _)
  have c := sumI_mono fun i => census_mono 1 1 (f i)
  simp only [census_add,census_mul,sumI_add,sumI_mul] at c
  have eq : sumI (fun i => census 1 1 (M i)) = subtotal K (emptyAt L) := by
    rw [←census_sumI 1 1 M]; simp only [r.mark,subtotal]
  change sumI (fun i => subtotal (M i) (breadth M i)) ≤
    4 * sumI (fun i => census 1 1 (M i)) + sumI (fun i => census 1 1 (gain M i)) at c
  rw [eq] at c
  have := pressure h r
  omega

theorem global_gain (h : Double L) :
    ∃ J M, Runs L J M ∧ (∀ x, J x = 1 → count L x = 0 ∨ count L x = 2) ∧
      6*4^d + 6*heavyMass L ≤
        sumI (fun i => census 1 1 (gain M i)) + 6*(2^d * L.length) + 3*heavyLoad L := by
  obtain ⟨F,p⟩ := whole h
  obtain ⟨J,M,r,t,k⟩ := retain h p
  have e : subtotal (fun _ => 1) (count L) = 2^d*L.length := by
    simp only [subtotal,Nat.one_mul]; exact census_count L
  rw [e,census_const,show 1+3*1=4 by decide] at k
  have m : subtotal J (count L) = 2*subtotal J (occupied L) := by
    unfold subtotal; rw [←census_mul]; apply congrArg (census 1 1)
    funext x
    by_cases z : J x = 0
    · simp [z]
    rcases t x (by have := r.binary x; omega) with b|b <;> simp [occupied,b] <;> omega
  have := (local_mass h J).1
  have := pressure_gain h r
  refine ⟨J,M,r,t,?_⟩
  unfold heavyMass heavyLoad
  omega

end Ternary.Active.Refine.Foot
