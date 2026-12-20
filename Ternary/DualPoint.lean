import Ternary.DualFee

/-! Pointwise balance with both relays and the old charge Q.
The two copies of the old unit keep all coefficients integral. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier

noncomputable def spent (L : List (Box d)) (x : Window d) :=
  basic L x * crowd L x + premium L x * stars L x

noncomputable def rebate (L : List (Box d)) (x : Window d) :=
  112 * Refine.late L x + 36 * late L x

theorem hole (cov : Double L) (z : count L x = 0) :
    240 ≤ 2 * sumI (fun i => owe L i x) + rebate L x := by
  obtain ⟨i,hi⟩ := live_at cov z
  have eq : many L (rank L) i x = crowd L x := by
    change sumI (fun j => if rank L j = rank L i then field L j x % 2 else 0) = sumI (vote L x)
    apply congrArg sumI
    funext j
    by_cases e : serves L j x
    · have b := Nat.le_antisymm (e.1.2 i hi.1.1) (hi.1.2 j e.1.1)
      simp [vote,e,b,e.1.1]
    by_cases b : rank L j = rank L i
    · have f : field L j x % 2 ≠ 1 := by
        intro c
        exact e ⟨⟨c,fun k hk => by rw [b]; exact hi.1.2 k hk⟩,axis x j,by rw [put_back,z]⟩
      simp [vote,e,b]; omega
    simp [vote,e,b]
  obtain ⟨j,u,v⟩ := Cascade.starred cov z
  rcases Nat.eq_or_lt_of_le (hi.1.2 j v) with e|e
  · have g : serves L j x :=
      ⟨⟨v,fun k t => by rw [←e]; exact hi.1.2 k t⟩,axis x j,by rw [put_back,z]⟩
    have h := sumI_ge (fun i => owe L i x) j
    rw [show owe L j x = 120 by simp [owe,emptyAt,z,u,vote,g]] at h; omega
  have low : floorPay (crowd L x) * crowd L x ≤ sumI (fun i => owe L i x) := by
    unfold crowd
    rw [←sumI_mul]
    apply sumI_mono; intro k
    simp only [owe,emptyAt,z,ite_true,Nat.mul_one]
    apply Nat.mul_le_mul_right
    unfold floorPay crowd; repeat' first | omega | split
  unfold rebate
  by_cases a : crowd L x = 1
  · have g : Refine.late L x = 1 := ite_eq_left ⟨i,hi.1,eq.trans a,j,v,e⟩
    rw [g]; rw [a] at low; unfold floorPay at low; simp at low; omega
  by_cases b : crowd L x = 2
  · have g : late L x = 1 := ite_eq_left ⟨i,hi.1,eq.trans b,j,v,e⟩
    rw [g]; rw [b] at low; unfold floorPay at low; simp at low; omega
  have l : 1 ≤ crowd L x := Nat.le_trans (by simp [vote,hi]) (sumI_ge _ i)
  by_cases h : crowd L x = 3
  · rw [h] at low; unfold floorPay at low; simp at low; omega
  rw [show floorPay (crowd L x) = 30 by simp [floorPay,a,b,h]] at low; omega

theorem reserve (L : List (Box d)) (x : Window d) :
    11 * rebate L x ≤
      if crowd L x ≤ 1 then 1232 else if crowd L x = 2 then 396 else 0 := by
  have u := separate L x
  have a : Refine.late L x ≠ 0 → crowd L x ≤ 1 := by
    intro h; unfold Refine.late at h; split at h
    · rename_i p; exact earlier p
    contradiction
  have b : late L x ≠ 0 → crowd L x ≤ 2 := by
    intro h; unfold late at h; split at h
    · rename_i p; exact earlier p
    contradiction
  unfold rebate
  split <;> (try split) <;> omega

private theorem light (cov : Double L) (w : Five L) (z : count L x = 2) :
    9 * (book L x + 2 * spent L x) + 11 * rebate L x ≤ 2160 + 18 * load L x := by
  have h := Carrier.cap w x
  have u := star_cap L x
  have r := reserve L x
  have m := ceiling L x
  obtain ⟨a,b⟩ := tariff cov z
  rw [bill_size w]
  simp only [spent,basic,premium,z,ite_true] at *
  rcases (show crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
      crowd L x = 4 ∨ crowd L x = 5 by omega) with t|t|t|t|t|t <;>
    simp [t,ordinary] at r ⊢ <;> omega

theorem valid (cov : Double L) (w : Five L) (x : Window d) :
    2160 + 9 * book L x + 18 * sumI (fun i => income L i x) +
        11 * (occupied L x * rebate L x) ≤
    2160 * count L x + 18 * load L x + 18 * sumI (fun i => owe L i x) +
        9 * (emptyAt L x * rebate L x) := by
  have e : sumI (fun i => income L i x) = spent L x := by
    simp only [income,sumI_add,sumI_mul,spent,crowd,Carrier.stars]
  rw [e]
  have g := ceiling L x
  by_cases z : count L x = 0
  · have b := hole cov z
    simp [spent,basic,premium,occupied,emptyAt,z]; omega
  simp only [occupied,emptyAt,ite_eq_right z,Nat.zero_mul,Nat.one_mul,Nat.mul_zero,Nat.add_zero]
  by_cases n : count L x = 2
  · have := light cov w n; omega
  have a : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  have b := Carrier.cap w x
  have t := reserve L x
  simp only [spent,basic,premium,ite_eq_right n,Nat.zero_mul,Nat.add_zero]
  split at t
  · rename_i u
    have := Nat.mul_le_mul_left (21*count L x-30) u
    omega
  split at t
  · rename_i u; rw [u]; omega
  have := Nat.mul_le_mul_left (21*count L x-30) b
  omega

end Ternary.Active.Refine.Foot.Offset.Dual
