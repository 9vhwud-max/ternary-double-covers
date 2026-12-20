import Ternary.FootCore

/-! A tight core in every component of size at most six. A marked line
can never contain just one positive position with N greater than two:
parity excludes four and the box triangle inequality excludes six or more. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {M : Fin d → Window d → Nat}

def large (L : List (Box d)) (K : Window d → Nat) (v : Window d) :=
  if 4 ≤ count L v then K v else 0

private theorem line_test (n b c z : Cut → Nat)
    (bound : ∀ u, 2*n u ≤ sum4 n ∧ n u % 4 + 2*c u = 2 ∧
      z u = (if n u = 0 then 1 else 0) ∧ b u = (if 4 ≤ n u then 1 else 0))
    (one : sum4 z = 1) (odd : sum4 c % 2 = 1) :
    sum4 b = 0 ∨ 2 ≤ sum4 b := by
  have aux (u) : 2*n u ≤ sum4 n ∧ n u % 4 + 2*c u = 2 ∧
      ((n u = 0 ∧ z u = 1 ∧ b u = 0) ∨ (n u = 2 ∧ z u = 0 ∧ b u = 0) ∨
        (4 ≤ n u ∧ z u = 0 ∧ b u = 1)) := by
    obtain ⟨a,d,e,f⟩ := bound u
    refine ⟨a,d,?_⟩
    split at e <;> split at f <;> omega
  have a := aux none
  have e := aux (some 0)
  have f := aux (some 1)
  have g := aux (some 2)
  simp only [sum4,sum3] at *
  omega

theorem paired (h : Double L) (r : Runs L K M) (i : Fin d) (x : Window d)
    (m : M i x ≠ 0) :
    allAt i (large L K) x = 0 ∨ 2 ≤ allAt i (large L K) x := by
  obtain ⟨s,q⟩ := r.stays i x m
  apply line_test (fun u => count L (put x i u)) (fun u => large L K (put x i u))
    (fun u => carry L (put x i u)) (fun u => emptyAt L (put x i u))
  · intro u
    exact ⟨(on_line h i x u).1,carry_formula h _,rfl,by simp only [large,q]⟩
  · have le := odd_unique h i x s.1.1
    obtain ⟨v,hv⟩ := s.2
    obtain ⟨_,_,_,_,_,p⟩ := arrange (fun _ => 0) v
    unfold allAt at le
    rw [←p] at le ⊢
    rw [show emptyAt L (put x i v) = 1 by simp [emptyAt,hv]] at le ⊢
    omega
  exact (line_carry L x i).trans s.1.1

/-- Remove a nonempty set of positive vertices meeting every chosen line
zero or at least twice. Each deleted hole costs at least two incidences. -/
theorem bulk (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) (W : Window d → Nat) (nz : 0 < census 1 1 W)
    (inside : ∀ x, W x ≠ 0 → W x = K x ∧ count L x ≠ 0)
    (twice : ∀ i v, M i v ≠ 0 → allAt i W v = 0 ∨ 2 ≤ allAt i W v) :
    2*subtotal W (count L) + 2 ≤ 2*census 1 1 W + subtotal W (degree M) := by
  let J := trim L K M W
  obtain ⟨sub,kept⟩ := trim_runs h r W
  have plus (v) : J v + W v ≤ K v := by
    by_cases w : W v = 0
    · simpa only [w,Nat.add_zero] using sub v
    obtain ⟨u,k⟩ := inside v w
    have j0 : J v = 0 := by simp [J,trim,k,w]
    simp [j0,u]
  have strict : census 1 1 J < census 1 1 K := by
    have s := census_mono 1 1 plus
    rw [census_add] at s
    change 0 < census 1 1 W at nz
    omega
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
  have ok := mini J _ kept sub strict
  unfold Deficient subtotal at *
  omega

theorem mass_drop (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) (nz : 0 < census 1 1 (large L K)) :
    6*census 1 1 (large L K) + 2 ≤ subtotal (large L K) (degree M) := by
  have a := bulk h r loss mini (large L K) nz (by
    intro v w; unfold large at *; split at w <;> simp_all <;> omega) (paired h r)
  have t : 4*census 1 1 (large L K) ≤ subtotal (large L K) (count L) := by
    rw [←census_mul]
    apply census_mono; intro v
    unfold large; split
    · rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (by assumption)
    simp
  omega

theorem tight (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) (six : ∀ x, degree M x ≤ 6) :
    ∀ v, K v = 1 → count L v = 0 ∨ count L v = 2 := by
  intro v k
  have c : count L v % 4 + 2*carry L v = 2 := carry_formula h v
  by_cases b : 4 ≤ count L v
  · have p := point_lower (large L K) v
    rw [show large L K v = 1 by simp [large,b,k]] at p
    have a := mass_drop h r loss mini p
    have z := census_mono 1 1 (fun x => Nat.mul_le_mul_left (large L K x) (six x))
    simp only [Nat.mul_comm _ 6,census_mul] at z
    unfold subtotal at a; omega
  omega

theorem degree_bound (h : Double L) (r : Runs L K M)
    {s : Nat} (w : ∀ i, sumI (component L i) ≤ s) (x : Window d) :
    degree M x ≤ s := by
  by_cases p : ∃ i, allAt i (M i) x ≠ 0
  · obtain ⟨i,m⟩ := p
    apply Nat.le_trans _ (w i)
    apply sumI_mono; intro j
    by_cases u : allAt j (M j) x = 0
    · omega
    have e := linked (r.line i x m).1 (r.line j x u).1
    simp only [component,e.1,e.2,and_self,ite_true]
    exact r.unit h j x
  have n (i) : allAt i (M i) x = 0 := Classical.byContradiction fun t => p ⟨i,t⟩
  simp [degree,n,sumI_zero]

end Ternary.Active.Refine.Foot
