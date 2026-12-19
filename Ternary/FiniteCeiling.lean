import Ternary.Tower
import Ternary.FiniteProfiles
import Ternary.StepFloor

/-!
# Exact ceilings in dimensions nine through eleven

Project the three integer histograms down through every dimension. The
projections need not be integral; there is no intermediate rounding rule.
At ranks ≤ 8 use the balanced triangle lower envelope, and above that
use the weaker diagonal estimate. A single family of tests now covers
both nonlinear and linear prices.
-/
namespace Ternary.Chart.Relax
variable {n d D m U B : Nat} {h : Nat → Nat → Nat}

private theorem low_linear (s : Majorant n) (t k : Nat) (ht : t ≤ n) (hk : k ≤ n) :
    25200*s.F t + s.F (t+1)*lowScore k ≤ 840*s.K k t := by
  unfold lowScore
  split
  · exact Step.majorant_floor s t k ht hk (by omega)
  · have := floor_price s k t hk ht
    grind

private theorem low_step (k : Nat) : lowScore k ≤ Step.score k := by
  by_cases hk : k ≤ 8
  · simp [lowScore, hk]
  · simp only [lowScore, hk]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
    rw [Nat.add_comm 9]
    change 5600*(u+9) ≤ 15120*(u+9)
    omega

private theorem to_step (F : Nat → Nat) (paid : Paid h D n F) :
    2^n*D*allWeight n (fun t => 50400*F t) 0 ≤ evalPrice h n (Step.budget n F) := by
  apply Nat.le_trans paid
  apply monotone
  intro k r e
  apply Nat.mul_le_mul_left
  unfold lowPrice Step.budget
  apply Nat.mul_le_mul_left
  apply cw_le
  intro j _ _
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (low_step k)) _

private theorem to_layer (s : Majorant n) (paid : Paid h D n s.F) :
    2^n*D*allWeight n (fun t => 60*s.F t) 0 ≤ evalPrice h n (layerPrice s) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 840 by decide)
  have eq : 840*(2^n*D*allWeight n (fun t => 60*s.F t) 0) =
      2^n*D*allWeight n (fun t => 50400*s.F t) 0 := by
    rw [Nat.mul_left_comm, weighted, weighted, ← scale]
    congr 1
    exact agree (fun k r _ => by grind)
  rw [eq]
  apply Nat.le_trans paid
  unfold evalPrice
  rw [← scale]
  apply monotone
  intro k r e
  unfold lowPrice layerPrice
  rw [Nat.mul_left_comm 840, Nat.mul_left_comm 840, ← cw_scale _ 840]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply cw_le
  intro j _ hj
  exact low_linear s j k (by omega) (by omega)

theorem Profile.ceiling (ht : Profile d m) (p : Price d (fun _ => U) B) : B ≤ m*U := by
  obtain ⟨D,h,hp,h0,adj,small,four,six,pay,hm⟩ := ht
  have test := Price.extend h0 adj (fun n hn _ => small n hn)
    (fun _ => four) (fun _ => six)
    (fun n hn s => to_layer s (paid_all (pay n hn) s.F))
    (fun n hn F => to_step F (paid_all (pay n hn) F)) p (Nat.le_refl _)
  rw [const_eval, hm] at test
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n := d)) hp)
  exact Nat.le_trans test (Nat.le_of_eq (by ac_rfl))

theorem exact_nine :
    Price 9 (fun _ => 1) 489 ∧
    ∀ {U B}, Price 9 (fun _ => U) B → B ≤ 489*U :=
  ⟨Price.small (by decide),fun p => profile9.ceiling p⟩

theorem exact_ten :
    Price 10 (fun _ => 1) 916 ∧
    ∀ {U B}, Price 10 (fun _ => U) B → B ≤ 916*U :=
  ⟨Price.small (by decide),fun p => profile10.ceiling p⟩

theorem exact_eleven :
    Price 11 (fun _ => 1) 1724 ∧
    ∀ {U B}, Price 11 (fun _ => U) B → B ≤ 1724*U :=
  ⟨Price.small (by decide),fun p => profile11.ceiling p⟩

/-- In every dimension that remains unresolved, this family of
proofs falls short even after the permitted final rounding. -/
theorem gap_from_nine (hd : 9 ≤ d) (p : Price d (fun _ => U) B) : B ≤ (2^d-1)*U := by
  rcases (show d=9 ∨ d=10 ∨ 11 ≤ d by omega) with rfl|rfl|h
  · exact Nat.le_trans (profile9.ceiling p) (Nat.mul_le_mul_right U (by decide))
  · exact Nat.le_trans (profile10.ceiling p) (Nat.mul_le_mul_right U (by decide))
  · exact tower_gap h p

/-- Unlike a constant-price ceiling, this tests any row whatsoever.
The projected witnesses are checked at every lower rank. -/
theorem Price.test9 {g : Nat → Nat} {b : Nat} (p : Price 9 g b) :
    2^9*D9*b ≤ evalPrice h9 9 g := by
  have adj : ∀ k t : Fin 9, k.val+t.val < 9 →
      h9 k.val (t.val+1)+h9 (k.val+1) t.val = 3*h9 k.val t.val := by decide +kernel
  have small : ∀ n : Fin 10, 2^n.val*D9*floorSize n.val ≤ mass n.val h9 := by decide +kernel
  exact Price.extend (d:=9) (h:=h9) (D:=D9) (by decide +kernel)
    (fun k t ht => adj ⟨k,by omega⟩ ⟨t,by omega⟩ ht)
    (fun n hn _ => small ⟨n,by omega⟩)
    (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    (fun n hn s => to_layer s (paid_all (paid9 ⟨n,by omega⟩) s.F))
    (fun n hn F => to_step F (paid_all (paid9 ⟨n,by omega⟩) F)) p (by decide)

end Ternary.Chart.Relax
