import Ternary.OffsetTriple
import Ternary.OffsetTripleThin
import Ternary.Basin

/-! The union of all islands with a strict deficit after their reserve
is charged. Its complement can be discarded in the global balance,
even if there are also islands whose unadjusted mass is exactly full. -/
namespace Ternary.Active.Refine.Foot.Offset
open Chart Lower Cascade SupportCode
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
    {a x : Window d} {i : Fin d}

def thinMass (L : List (Box d)) (x : Window d) :=
  total L (fun b => oddHit x b * thinFee b)

theorem thin_total (L : List (Box d)) : census 1 1 (thinMass L) = 2^d * total L thinFee := by
  unfold thinMass
  rw [census_total 1 1 L (fun x b => oddHit x b * thinFee b)]
  simp only [Nat.mul_comm (oddHit _ _) (thinFee _),census_mul,odd_count,
    Nat.mul_comm (thinFee _) (2^d),total_scale]

def loss (L : List (Box d)) (K : Window d → Nat) : Prop :=
  120*subtotal K (count L) <
    120*census 1 1 K + 40*subtotal K (single L) + subtotal K (thinMass L)

noncomputable def needy (L : List (Box d)) (x : Window d) : Nat := by
  classical
  exact if ∃ K a i, Island L K a i ∧ loss L K ∧ K x ≠ 0 then 1 else 0

theorem needy_bin (L : List (Box d)) : ∀ x, needy L x ≤ 1 := by
  intro x
  unfold needy; split <;> omega

theorem needy_mem (u : Island L K a i) (b : loss L K) (p : K x ≠ 0) :
    needy L x = 1 := ite_eq_left ⟨K,a,i,u,b,p⟩

theorem needy_iff : needy L x ≠ 0 ↔ ∃ K a i, Island L K a i ∧ loss L K ∧ K x ≠ 0 := by
  classical
  simp [needy]

theorem needy_closed (L : List (Box d)) : ClosedOn L (needy L) := by
  intro x i s u
  by_cases v : needy L x ≠ 0
  · obtain ⟨K,a,j,r,b,p⟩ := needy_iff.mp v
    exact (needy_mem r b (show K (put x i u) ≠ 0 by rw [r.closed x i s u]; exact p)).trans
      (needy_mem r b p).symm
  rw [show needy L x = 0 by omega]
  apply Classical.byContradiction
  intro nz
  obtain ⟨K,a,j,r,b,p⟩ := needy_iff.mp nz
  rw [r.closed x i s u] at p
  exact v (needy_iff.mpr ⟨K,a,j,r,b,p⟩)

private theorem outside_fixed (p : Walk L a x) :
    outside (needy L) x = outside (needy L) a := by
  induction p with
  | here => rfl
  | @step v i _ s u ih =>
    unfold outside at *
    rw [needy_closed L v i s u,ih]

private theorem island_loss (h : Double L) (b : ∀ x, K x ≤ 1) (cl : ClosedOn L K)
    (paths : ∀ a x, K a ≠ 0 → K x ≠ 0 → Walk L a x) (e : loss L K) :
    ∃ a i, Island L K a i := by
  have f (x) (p : count L x ≠ 0) :
      120 + 40*single L x + thinMass L x ≤ 120*count L x := by
    have u : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    have s : single L x ≤ 1 := by unfold single; split <;> omega
    have t : thinMass L x ≤ 4*count L x := by
      unfold count thinMass
      rw [←total_scale]
      apply total_le; intro b _
      rw [Nat.mul_comm (oddHit _ _)]
      apply Nat.mul_le_mul_right; unfold thinFee; split <;> (try split) <;> omega
    omega
  obtain ⟨a,ka,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction
    intro no
    have l (x) : 120*K x + 40*(K x * single L x) + (K x * thinMass L x) ≤
        120*(K x * count L x) := by
      by_cases m : K x = 0
      · simp [m]
      simpa [show K x = 1 by have := b x; omega] using f x (fun q => no ⟨x,m,q⟩)
    have t := census_mono 1 1 l
    simp only [census_add,census_mul] at t
    exact Nat.not_lt_of_le t e
  obtain ⟨i,s⟩ := live_at h z
  have fixed (x) (p : K x ≠ 0) := (fixed_outside s (paths a x ka p)).1
  exact ⟨a,i,b,cl,by have := b a; omega,z,s,fun c => paths a c ka,fixed,
    size_bound _ _ _ b fixed⟩

theorem needy_rest (h : Double L) :
    120*census 1 1 (outside (needy L)) + 40*subtotal (outside (needy L)) (single L) +
      subtotal (outside (needy L)) (thinMass L) ≤ 120*subtotal (outside (needy L)) (count L) := by
  let R := outside (needy L)
  let f (x) := 120*(R x * count L x)
  let g (x) := 120*R x + 40*(R x * single L x) + (R x * thinMass L x)
  suffices census 1 1 g ≤ census 1 1 f by
    simp only [g,f,census_add,census_mul] at this
    exact this
  apply Nat.le_of_not_lt; intro bad
  obtain ⟨K,b,cl,q,paths⟩ := minimal f g bad L
  obtain ⟨c,kc,rc⟩ : ∃ c, K c ≠ 0 ∧ R c ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply Nat.not_lt_of_le _ q
    apply census_mono
    intro x
    by_cases m : K x = 0
    · simp [m]
    have u : R x = 0 := Classical.byContradiction fun v => no ⟨x,m,v⟩
    simp [g,f,u]
  have r : R c = 1 := by unfold R outside at *; omega
  have kr (x) : K x * R x = K x := by
    by_cases m : K x = 0
    · simp [m]
    have v : R x = 1 := (outside_fixed (paths c x kc m)).trans r
    rw [v,Nat.mul_one]
  have e : loss L K := by
    have t (x n z) : K x * (n * (R x * z)) = n * (K x * z) := by
      rw [Nat.mul_left_comm (K x) n,←Nat.mul_assoc (K x),kr]
    simp only [f,g,Nat.mul_add,t,←Nat.mul_assoc (K _) (R _),Nat.mul_left_comm (K _) 120,kr,census_add,census_mul] at q
    exact q
  obtain ⟨a,i,u⟩ := island_loss h b cl paths e
  exact rc (by rw [show R c = 1 - needy L c from rfl,needy_mem u e kc])

end Ternary.Active.Refine.Foot.Offset
