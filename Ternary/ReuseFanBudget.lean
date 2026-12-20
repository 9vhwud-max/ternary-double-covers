import Ternary.ReuseFanLine

/-! A new total charge, leaving the previous island union and outside
surplus unchanged; only count unshared star holes. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier.FF
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

open Cascade

noncomputable def spent (L : List (Box d)) (x : Window d) :=
  basic L x * crowd L x + premium L x * stars L x

noncomputable def load (L : List (Box d)) (x : Window d) :=
  spent L x - 120 * (count L x - 1)

theorem star_cap (L : List (Box d)) (x : Window d) : stars L x ≤ crowd L x := by
  apply sumI_mono
  intro i
  unfold primary
  split <;> omega

theorem bill_size (w : Five L) (x : Window d) :
    load L x =
    if count L x = 2 then
      if crowd L x = 4 then 20*stars L x - 40
      else if crowd L x = 5 then 28*stars L x - 60 else 0
    else 0 := by
  have c := cap w x
  unfold load spent basic premium ordinary
  by_cases m : count L x = 2
  · simp only [m]
    repeat' first | omega | split
  rw [ite_eq_right m,ite_eq_right m,ite_eq_right m,Nat.zero_mul,Nat.add_zero]
  have h := Nat.mul_le_mul_left (24*(count L x - 1)) c
  rw [Nat.mul_comm _ 5,←Nat.mul_assoc] at h
  omega

theorem size_spec (w : Five L) (e : load L x ≠ 0) :
    count L x = 2 ∧ 4 ≤ crowd L x ∧ 3 ≤ stars L x ∧
      load L x ≤ 80 ∧ (crowd L x = 4 → load L x ≤ 40) := by
  have u := star_cap L x; have v := cap w x
  rw [bill_size w] at e ⊢
  split at e
  · rename_i z
    rw [ite_eq_left z]
    split at e
    · rename_i r; rw [ite_eq_left r]; omega
    rename_i r; rw [ite_eq_right r]
    split at e
    · rename_i b; rw [ite_eq_left b]; omega
    contradiction
  contradiction

private theorem tab (cov : Double L) (w : Five L) (x : Window d) :
    120 + 80 * single L x + sumI (fun i => income L i x) ≤
      120 * count L x + load L x + sumI (fun i => owe L i x) := by
  have a : sumI (fun i => income L i x) = spent L x := by
    simp only [income,sumI_add,sumI_mul,spent,crowd,stars]
  have b : sumI (fun i => owe L i x) = 2*(emptyAt L x * sumI (fun i => pay L i x)) := by
    unfold owe
    simp only [Nat.mul_assoc,Nat.mul_comm (pay _ _ _) (emptyAt _ _),sumI_mul]
  rw [a,b]
  by_cases z : count L x = 0
  · obtain ⟨i,p⟩ := live_at cov z
    have r : reserve L x = 0 := ite_eq_left ⟨i,p⟩
    have t := pooled w x
    rw [r] at t
    simp [single,z,emptyAt,spent,premium,basic]; omega
  have h : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
  by_cases l : crowd L x ≤ 1
  · have s : single L x = 1 := ite_eq_left ⟨by omega,l⟩
    have t : spent L x ≤ 40*(count L x - 1) := by
      unfold spent premium basic
      by_cases e : count L x = 2
      · simp [e,ordinary,Nat.le_trans l (show 1 ≤ 3 by decide)]; omega
      rw [ite_eq_right e,ite_eq_right e,Nat.zero_mul,Nat.add_zero]
      have := Nat.mul_le_mul_left (24*(count L x - 1)) l
      omega
    omega
  have s : single L x = 0 := ite_eq_right (by omega)
  unfold load; omega

private theorem sum_dir (f : Fin d → Window d → Nat) :
    subtotal K (fun x => sumI (fun i => f i x)) = sumI (fun i => subtotal K (f i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i c => K c * f i c)

theorem local_budget (cov : Double L) (w : Five L) (cl : ClosedOn L K) :
    120*census 1 1 K + 80*subtotal K (single L) ≤
    120*subtotal K (count L) + subtotal K (load L) +
      56*subtotal K (fun x => sumI (fun i => extra L i x)) := by
  have row (i) : subtotal K (owe L i) ≤ subtotal K (income L i) +
      56*subtotal K (extra L i) := by
    have b : subtotal K (owe L i) ≤ subtotal K (fun y => income L i y + 56*extra L i y) := by
      apply along_closed cl i
      · intro y p; simp [owe,pay,vote,p]
      intro y; simpa only [allAt,sum4,sum3,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
        using line cov w i y
    simpa only [subtotal,Nat.mul_add,Nat.mul_left_comm _ 56,census_add,census_mul] using b
  have a := sumI_mono row
  rw [sumI_add,sumI_mul,←sum_dir (owe L),←sum_dir (income L),←sum_dir (extra L)] at a
  have b := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (tab cov w x))
  simp only [Nat.mul_add,Nat.mul_left_comm _ 120,Nat.mul_left_comm _ 80,Nat.mul_comm _ 120,
    census_add,census_mul] at b
  unfold subtotal at *
  dsimp only at a ⊢
  omega

theorem transferred (cov : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1)
    (cl : ClosedOn L K) :
    1080*census 1 1 K + 720*subtotal K (single L) ≤
      1080*subtotal K (count L) + 9*subtotal K (load L) + 616*census 1 1 (single L) := by
  have row (x) : K x * sumI (fun i => extra L i x) + occupied L x * late L x ≤ late L x := by
    have t := Nat.mul_le_mul_right (sumI (fun i => extra L i x)) (bin x)
    have := sum_extra L x; omega
  have b := census_mono 1 1 row
  rw [census_add] at b
  have := local_budget cov w cl
  have := census_mono 1 1 (late_single L)
  have := late_occupied cov w
  unfold subtotal at *
  dsimp only at *
  omega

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

end Ternary.Active.Refine.Foot.Offset.Carrier.FF
