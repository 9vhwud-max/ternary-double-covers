import Ternary.OrbitShadow

/-! Tangent prices: the square error is nonnegative for every degree. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b : Box d}
  {B : List (Box d)} {A : Box d → Fin d → Window d → Nat}

noncomputable def need (L : List (Box d)) (x : Window d) :=
  deg L x - 3*(count L x - 1)

theorem point (cov : Double L) (y : Window d) :
    6 + 2 * deg L y + saved L y ≤
    6 * count L y + 6 * emptyAt L y + 2 * need L y := by
  by_cases z : count L y = 0
  · have r (i) : bit L y i = 0 := by simp [bit,z]
    simp [deg,funext r,sumI_zero,saved,emptyAt,z]
  have p : count L y % 4 + 2 * carry L y = 2 := carry_formula cov y
  unfold saved need
  by_cases u : deg L y ≤ 3
  · have e : count L y * (3 - deg L y) + count L y * deg L y = count L y * 3 := by
      rw [←Nat.mul_add,Nat.sub_add_cancel u]
    have := Nat.mul_le_mul_right (deg L y) (show 2 ≤ count L y by omega)
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : 3 ≤ deg L y),Nat.mul_zero]
  omega

theorem deficit (cov : Double L) :
    6 * 4^d + 2^d * total L rate + carryOver L ≤
    6 * (2^d * L.length) + 2 * census 1 1 (need L) := by
  have a := census_mono 1 1 (point cov)
  rw [census_add,census_add,census_const,census_mul,census_add,census_add,
    census_mul,census_mul,census_mul,census_count] at a
  rw [show 1+3*1=4 by rfl] at a
  have u := cover cov
  have t := saved_bound cov
  unfold carryOver holes
  unfold holes at u; omega

private theorem sq (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm c a]
    omega
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm c b]
  omega

theorem tangent (H t : Nat) : H*H*(t-3) ≤ (H*H-6*H+3*t)*t := by
  by_cases k : t ≤ 3
  · rw [Nat.sub_eq_zero_of_le k,Nat.mul_zero]; exact Nat.zero_le _
  have u := Nat.mul_le_mul_right t (show H*H ≤ H*H-6*H + 6*H by omega)
  rw [Nat.add_mul,Nat.mul_assoc 6] at u
  have z : H*H*(t-3) + H*H*3 = H*H*t := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (show 3≤t by omega)]
  have e := sq H t
  rw [Nat.add_mul,Nat.mul_assoc 3]
  omega

theorem item (f : Box d → Nat) (m : b ∈ B) : f b ≤ total B f := by
  induction B with
  | nil => contradiction
  | cons c C ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with h|h
    · rw [h]; omega
    have := ih h; omega

theorem paid (cov : Double L) (r : Routed L B A) (H : Nat) (x : Window d) :
    H*H*need L x ≤ total B (fun b => sumI (fun i => ticket L A H b i x)) := by
  by_cases n : Hot L x
  case neg =>
    unfold Hot at n; rw [need,Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]
    exact Nat.zero_le _
  have f (i : Fin d) : price L H x * bit L x i ≤ total B (fun b => ticket L A H b i x) := by
    by_cases p : bit L x i = 0
    · simp [p]
    obtain ⟨b,m,u⟩ := r.full _ _ ⟨n,p⟩
    apply Nat.le_trans _ (item _ m)
    simp only [ticket,u,Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show bit L x i ≤ 1 by unfold bit; split <;> omega))
      (Nat.le_of_eq (Nat.mul_one _))
  have g := sumI_mono f
  rw [sumI_mul,sumI_swap B (fun i b => ticket L A H b i x)] at g
  apply Nat.le_trans _ g
  apply Nat.le_trans _ (tangent H (deg L x))
  apply Nat.mul_le_mul_left
  have t : count L x ≠ 0 := by
    intro z
    have v (i) : bit L x i = 0 := by simp [bit,z]
    simp [Hot,deg,funext v,sumI_zero] at n
  have p : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  unfold need; omega

theorem demand (cov : Double L) (r : Routed L B A) (H : Nat) :
    H*H*census 1 1 (need L) ≤
    total B (fun b => census 1 1 (fun x => sumI (fun i => ticket L A H b i x))) := by
  have u := census_mono 1 1 (paid cov r H)
  rw [census_mul,census_total 1 1 B (fun x b => sumI (fun i => ticket L A H b i x))] at u
  exact u

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
