import Ternary.FreeVolume
import Ternary.FreeFloor

/-! Unrestricted cross-island balance. No SCC assumptions, and no
loss from charging all completions to every available partner. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
open Dual Carrier
variable {p : Pair d} {C : List (Pair d)}

noncomputable def saved (L : List (Box d)) (x : Window d) :=
  count L x * (3 - deg L x)

noncomputable def rest (L : List (Box d)) (C : List (Pair d)) (x : Window d) :=
  6 * count L x + 6 * emptyAt L x + 2 * total C (billAt L x) -
    (6 + 2 * deg L x + saved L x)

noncomputable def carryOver (L : List (Box d)) :=
  2 * census 1 1 (deg L) - 6 * holes L

noncomputable def credit (L : List (Box d)) (C : List (Pair d)) :=
  census 1 1 (saved L) + census 1 1 (rest L C) + carryOver L

theorem saved_bound (cov : Double L) :
    2^d * total L rate ≤ census 1 1 (saved L) := by
  have e : census 1 1 (fun y => total L (fun b => oddHit y b * rate b)) = 2^d * total L rate := by
    rw [census_total 1 1 L (fun y b => oddHit y b * rate b)]
    simp only [Nat.mul_comm (oddHit _ _) (rate _),census_mul,odd_count,
      Nat.mul_comm (rate _) (2^d),total_scale]
  rw [←e]
  apply census_mono; intro y
  simp only [saved,count,Nat.mul_comm (total _ _),←total_scale]
  apply total_le; intro b m
  by_cases z : oddHit y b = 1
  · have := physical cov (Foot.Offset.Carrier.marked.mpr ⟨m,z⟩)
    rw [z,Nat.one_mul,Nat.mul_one]; unfold rate; omega
  have a : oddHit y b = 0 := by unfold oddHit at *; omega
  simp [a]

theorem window (cov : Double L) (h : Index L C) (y : Window d) :
    6 + 2 * deg L y + saved L y + rest L C y =
    6 * count L y + 6 * emptyAt L y + 2 * total C (billAt L y) := by
  unfold rest
  apply Nat.add_sub_of_le
  by_cases z : count L y = 0
  · have r (i) : bit L y i = 0 := by simp [bit,z]
    simp [deg,funext r,sumI_zero,saved,emptyAt,z]
  have q := hub cov h z
  have p : count L y % 4 + 2 * carry L y = 2 := carry_formula cov y
  unfold saved
  by_cases u : deg L y ≤ 3
  · have e : count L y * (3 - deg L y) + count L y * deg L y = count L y * 3 := by
      rw [←Nat.mul_add,Nat.sub_add_cancel u]
    have := Nat.mul_le_mul_right (deg L y) (show 2 ≤ count L y by omega)
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : 3 ≤ deg L y),Nat.mul_zero]
  omega

theorem conservation (cov : Double L) (h : Index L C) :
    6 * 4^d + credit L C = 6 * (2^d * L.length) + 2 * total C (Free.volume L) := by
  have ex (T : List (Pair d)) :
      census 1 1 (fun x => total T (billAt L x)) = total T (Free.volume L) := by
    induction T with
    | nil => simp [census_const]
    | cons p T ih =>
      simp only [total_cons,census_add,ih]
      rw [show (fun x => billAt L x p) = row L p from funext (fun x => actual L x p)]
      rfl
  have r := congrArg (census 1 1) (funext (window cov h))
  rw [census_add,census_add,census_add,census_const,census_mul,
    census_add,census_add,census_mul,census_mul,census_mul,census_count,ex] at r
  have a := cover cov
  unfold credit carryOver holes
  unfold holes at a
  rw [show 1 + 3*1 = 4 by rfl] at r
  omega

theorem compensated (cov : Double L) (h : Index L C)
    (b : 2 * total C (Free.volume L) ≤ credit L C) :
    2^d ≤ L.length ∧
    ∀ K, (∀ x, K x ≤ 1) → census 1 1 K + census 1 1 (Cascade.outside K) ≤
      subtotal K (count L) + subtotal (Cascade.outside K) (count L) := by
  have t := conservation cov h
  have e : 4^d ≤ 2^d * L.length := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [←Nat.mul_pow,show 2*2=4 by decide]; exact e
  intro K m
  have a := Cascade.partition m (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const,Nat.one_mul] at a
  change census 1 1 K + census 1 1 (Cascade.outside K) = 4^d at a
  rw [a,Cascade.partition m (count L),census_count]; exact e

end Ternary.Active.Refine.Foot.Offset.Free
