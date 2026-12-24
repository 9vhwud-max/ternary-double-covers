import Ternary.SoraCredit

/-! Rank-three stability with no restriction on the rank-two graph. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def residual (L : List (Box d)) := 3*(d-1) - C L 2

theorem leaves_gap (H : Hub L s o) :
    residual L * (residual L - 2) ≤ gaps L s := by
  have p := sumI_mono (fun i => paired_le L s i)
  change sumI (paired L s) ≤ marks L s at p
  have t := gap_formula L s
  have r : residual L ≤ marks L s := by unfold residual; have := leaves H; omega
  apply Nat.le_trans (Nat.mul_le_mul r (Nat.sub_le_sub_right r 2))
  rw [Nat.mul_sub,Nat.mul_two]; omega

theorem leaves_square (H : Hub L s o) (e : free L s = 1) :
    (residual L)^2 ≤ gaps L s := by
  have p := sumI_mono (fun i => paired_le L s i)
  change sumI (paired L s) ≤ marks L s at p
  have t := gap_formula L s
  rw [e,Nat.one_mul] at t
  have r : residual L ≤ marks L s := by unfold residual; have := leaves H; omega
  rw [Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul r r); omega

/-- No condition on rank two. Even when the centre has neighbours, the only
overdraft from the ordered gap count comes from the five-box exceptions. -/
theorem stability_exception (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3) :
    6 * (residual L * (residual L - 2)) ≤ 6 * C L 3 + sumT (extra L) ∧
    5 * sumT (extra L) ≤ 6 * C L 3 := by
  obtain ⟨s,u,t⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b u t
  have := leaves_gap H; have := gap_budget H; omega

theorem stability (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3) :
    5 * ((3*(d-1)-C L 2) * (3*(d-1)-C L 2-2)) ≤ 6 * C L 3 := by
  have p := stability_exception h a b
  unfold residual at p; omega

theorem isolated_center (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : Xi L s = 3) (e : ∀ i, Xij L s i = 0) :
    5 * (3*(d-1)-C L 2)^2 ≤ 6 * C L 3 := by
  obtain ⟨j,u,t⟩ := star h a b
  have p : s=j := by
    by_cases r : s=j
    · exact r
    · have := t s r; omega
  subst j
  obtain ⟨o,H⟩ := getHub h a b c t
  have z := leaves_square H (free_eq e)
  unfold residual at z
  have := gap_bound H; omega

theorem no_exception (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : C L 2 = 2*(d-1)) (t : ∀ i j k, ¬ Five L i j k) :
    (d-1)^2 ≤ C L 3 := by
  obtain ⟨s,u,r,f,M⟩ := matching h a b c
  obtain ⟨o,H⟩ := getHub h a b u r
  have z : extra L = fun _ _ _ => 0 := by
    funext i j k; unfold extra; rw [ite_eq_right (t i j k)]
  have e := matched_exception H M
  rw [z] at e
  simp only [sumT,sumI_zero] at e
  omega

theorem nine_support {A : List (Box 9)} (h : Double A) (a : C A 0 = 0) (b : C A 1 = 3)
    (c : C A 2 = 16) : 54 ≤ C A 3 := by
  have t := quadratic h a b c
  change 320 ≤ 6 * C A 3 at t; omega

theorem low_residue (h : Double L) :
    (C L 0 + 2*C L 1 + 4*C L 2 + 8*C L 3) % 16 = (2*3^d) % 16 := by
  rw [← volume h]
  clear h
  unfold C
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [total_cons]
    match pairs x with
    | 0 => simp; omega
    | 1 => simp; omega
    | 2 => simp; omega
    | 3 => simp; omega
    | n+4 => simp [Nat.pow_add]; omega

theorem nine_near {A : List (Box 9)} (h : Double A) (a : C A 0 = 0) (b : C A 1 = 3)
    (c : C A 2 = 18) : 21 ≤ C A 3 := by
  have t := stability h a b
  rw [c] at t
  change 120 ≤ 6 * C A 3 at t
  have p := low_residue h
  rw [a,b,c] at p
  change (78+8*C A 3) % 16 = 6 at p; omega

end Ternary.Sora
