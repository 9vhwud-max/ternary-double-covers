import Ternary.CrossNine

/-! A retained payment from genuine heavy windows. No rank restriction. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Cushion
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d} {C : List (Pair d)}

noncomputable def saved (L : List (Box d)) (x : Window d) :=
  16*(count L x - 2) - 8*(deg L x - 5)

noncomputable def Htotal (L : List (Box d)) := census 1 1 (saved L)

theorem point (cov : Double L) (x : Window d) :
    24 + 8*deg L x + Cross.send L 4 x + saved L x ≤
      24*count L x + 24*emptyAt L x + Cross.due L x + Cross.takeIn L 4 x := by
  have u := Cross.price_cap L x
  by_cases z : count L x=0
  · have t (i) : bit L x i=0 := by simp [bit,z]
    have q : deg L x=0 := by rw [deg,funext t,sumI_zero]
    simp [emptyAt,saved,z,q]; omega
  have p : count L x%4 + 2*carry L x = 2 := carry_formula cov x
  unfold saved
  by_cases b : 3 ≤ deg L x
  · have a := Cross.no_send b 4
    unfold Cross.due
    by_cases m : count L x=2
    · omega
    have : 4 ≤ count L x := by omega
    omega
  omega

theorem kept (cov : Double L) :
    24*4^d + Htotal L ≤ 24*(2^d*L.length) + Cross.bill L := by
  have h := census_mono 1 1 (point cov)
  simp only [census_add,census_const,census_mul,census_count,Cross.zero_sum,
    show 1+3*1=4 by rfl] at h
  have := Free.cover cov
  unfold holes at *
  unfold Htotal Cross.bill; omega

theorem mass (cap : ∀ x, deg L x ≤ 5) :
    16*(2^d*L.length) ≤ Htotal L + 32*4^d := by
  have row (x) : 16*count L x ≤ saved L x + 32 := by
    have := cap x; unfold saved; omega
  have h := census_mono 1 1 row
  rw [census_mul,census_count,census_add,census_const,show 1+3*1=4 by rfl] at h
  exact h

theorem bill_cap (cov : Double L) (cap : ∀ x, deg L x ≤ 5) :
    Cross.bill L ≤ 16*4^d := by
  have row (x) : Cross.due L x ≤ 16 := by
    by_cases e : Cross.due L x=0
    · omega
    have n := Cross.nz e
    have t := cap x
    have : count L x%4+2*carry L x=2 := carry_formula cov x
    unfold Cross.due; omega
  have := census_mono 1 1 row
  rw [census_const,show 1+3*1=4 by rfl] at this
  exact this

theorem clearing (cov : Double L) (h : Index L C) :
    8 * total C (Free.volume L) + max (4 * (2^d * total L rate) + Cross.bonusAll L) (Htotal L) ≤
      4 * credit L C + Cross.bill L := by
  have := kept cov
  have := Cross.both cov
  have := conservation cov h
  omega

theorem compensated (cov : Double L) (h : Index L C)
    (e : Cross.bill L ≤ max (4 * (2^d * total L rate) + Cross.bonusAll L) (Htotal L)) :
    2 * total C (Free.volume L) ≤ credit L C ∧ 2^d ≤ L.length := by
  have q := clearing cov h
  exact ⟨by omega,(Free.compensated cov h (by omega)).1⟩

end Ternary.Active.Refine.Foot.Offset.Free.Cushion
