import Ternary.CarrierBudget

/-! Localize overdraw to the islands needing funds after the
80-unit booking. Other components keep their net surplus. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

open Cascade
variable {a : Window d}

def needs (L : List (Box d)) (K : Window d → Nat) : Prop :=
  120*subtotal K (count L) <
    120*census 1 1 K + 80*subtotal K (single L)

noncomputable def atRisk (L : List (Box d)) (x : Window d) : Nat := by
  classical
  exact if ∃ K a i, Island L K a i ∧ needs L K ∧ K x ≠ 0 then 1 else 0

theorem atRisk_bin (L : List (Box d)) : ∀ x, atRisk L x ≤ 1 := by
  intro x
  unfold atRisk; split <;> omega

theorem atRisk_mem (u : Island L K a i) (b : needs L K) (p : K x ≠ 0) :
    atRisk L x = 1 := ite_eq_left ⟨K,a,i,u,b,p⟩

theorem atRisk_iff : atRisk L x ≠ 0 ↔ ∃ K a i, Island L K a i ∧ needs L K ∧ K x ≠ 0 := by
  classical
  simp [atRisk]

theorem atRisk_closed (L : List (Box d)) : ClosedOn L (atRisk L) := by
  intro x i s u
  by_cases v : atRisk L x ≠ 0
  · obtain ⟨K,a,j,r,b,p⟩ := atRisk_iff.mp v
    exact (atRisk_mem r b (show K (put x i u) ≠ 0 by rw [r.closed x i s u]; exact p)).trans
      (atRisk_mem r b p).symm
  rw [show atRisk L x = 0 by omega]
  apply Classical.byContradiction
  intro nz
  obtain ⟨K,a,j,r,b,p⟩ := atRisk_iff.mp nz
  rw [r.closed x i s u] at p
  exact v (atRisk_iff.mpr ⟨K,a,j,r,b,p⟩)

private theorem outside_fixed (p : Walk L a x) :
    outside (atRisk L) x = outside (atRisk L) a := by
  induction p with
  | here => rfl
  | @step v i _ s u ih =>
    unfold outside at *
    rw [atRisk_closed L v i s u,ih]

private theorem island_needs (h : Double L) (b : ∀ x, K x ≤ 1) (cl : ClosedOn L K)
    (paths : ∀ a x, K a ≠ 0 → K x ≠ 0 → Walk L a x) (e : needs L K) :
    ∃ a i, Island L K a i := by
  have f (x) (p : count L x ≠ 0) :
      120 + 80*single L x ≤ 120*count L x := by
    have u : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    have s : single L x ≤ 1 := by unfold single; split <;> omega
    omega
  obtain ⟨a,ka,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction
    intro no
    have l (x) : 120*K x + 80*(K x * single L x) ≤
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

theorem atRisk_rest (h : Double L) :
    120*census 1 1 (outside (atRisk L)) + 80*subtotal (outside (atRisk L)) (single L) ≤ 120*subtotal (outside (atRisk L)) (count L) := by
  let R := outside (atRisk L)
  let f (x) := 120*(R x * count L x)
  let g (x) := 120*R x + 80*(R x * single L x)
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
  have e : needs L K := by
    have t (x n z) : K x * (n * (R x * z)) = n * (K x * z) := by
      rw [Nat.mul_left_comm (K x) n,←Nat.mul_assoc (K x),kr]
    simp only [f,g,Nat.mul_add,t,Nat.mul_left_comm (K _) 120,kr,census_add,census_mul] at q
    exact q
  obtain ⟨a,i,u⟩ := island_needs h b cl paths e
  exact rc (by rw [show R c = 1 - atRisk L c from rfl,atRisk_mem u e kc])



noncomputable def residual (L : List (Box d)) :=
  let R := outside (atRisk L)
  120*subtotal R (count L) - (120*census 1 1 R + 80*subtotal R (single L))

theorem settlement (cov : Double L) (w : Five L) :
    1080*4^d + 104*census 1 1 (single L) + 9*residual L ≤
      1080*(2^d*L.length) + 9*subtotal (atRisk L) (load L) := by
  have b := transferred cov w (atRisk_bin L) (atRisk_closed L)
  have s := partition (atRisk_bin L) (single L)
  have a := partition (atRisk_bin L) (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const,Nat.one_mul] at a
  change census 1 1 (atRisk L) + census 1 1 (outside (atRisk L)) = 4^d at a
  have n := partition (atRisk_bin L) (count L)
  rw [census_count] at n
  have := atRisk_rest cov
  simp only [residual]; omega

theorem paid (cov : Double L) (w : Five L)
    (c : 9*subtotal (atRisk L) (load L) ≤
      104*census 1 1 (single L) + 9*residual L) : 2^d ≤ L.length := by
  have h := settlement cov w
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]; omega

end Ternary.Active.Refine.Foot.Offset.Carrier
