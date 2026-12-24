import Ternary.WagtailExamples

/-! In a blocked column an odd total still costs three. Even rounding survives restriction. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem marginal_le (L : List (Box d)) (D : Distinct i j k) (v : Z) :
    Y L i j v ≤ sum3 (row L i k j v) := by
  unfold row Y; rw [sum3tot]
  apply total_le; intro x _
  rw [ite_eq_right D.1]
  simp only [ite_eq_right (show ¬(j=i ∨ j=k) from fun e => e.elim D.1.symm D.2.2)]
  change (if pairs x = wide x i + 1 then touch x i v * wide x j else 0) ≤ _
  have p : sum3 (fun w => touch x i v * touch x k w * wide x j) =
      touch x i v * (1+wide x k) * wide x j := by
    simp only [sum3,← Nat.add_mul,← Nat.mul_add,touch,wide,side_mass]
  split
  · next e =>
    rcases wide_bit x k with t|t
    · have u : pairs x = wide x i + wide x k + 1 := by omega
      simp only [u,ite_true,p,t,Nat.add_zero,Nat.mul_one]; exact Nat.le_refl _
    have : wide x j = 0 := by have := wide3 x D.1 D.2.1 D.2.2; omega
    rw [this,Nat.mul_zero]; exact Nat.zero_le _
  exact Nat.zero_le _

theorem margin_centre (H : Hub L s o) (D : Distinct s j k) (q : Xij L s k = 0)
    (odd : cells L s o s j k % 2 = 1) :
    3*cells L s o s j k + 3 ≤ 2*Xij L s j + 2*Xij L j k + 4*count L s j k := by
  let m := fun w => sum3 (fun v => row L s k j v w)
  have e : sum3 m = 2*Xij L s j + 2*Xij L j k + 4*count L s j k := by
    rw [row_mass L D,H.rest j D.1.symm,Nat.zero_add]
  have z : m (o k) ≠ 1 := by
    have r : Distinct k j s := ⟨D.2.2.symm,D.2.1.symm,D.1.symm⟩
    have lo := marginal_le L r (o k)
    have par := row_marginal L r (o k)
    have ne := Y_ne_one H.double H.noPoints k (H.rest k D.2.1.symm) j (o k)
    unfold m; simp only [row_symm L s k]
    change sum3 (row L k s j (o k)) ≠ 1
    intro h; rw [h] at lo par
    apply ne; omega
  have good (w : Z) (h : w ≠ o k) :
      3*col L s o s j k w ≤ m w ∧ col L s o s j k w % 2 = m w % 2 := by
    refine ⟨col_cost H D q w,?_⟩
    simp only [col,lit,m,blocked,h,D.2.1.symm,true_and,false_and,
      or_self,ite_false,sum3]; omega
  obtain ⟨v,w,a,b,c⟩ := other (o k)
  have p := good v a
  have r := good w b
  rw [perm3 m a b c] at e
  rw [cells,perm3 _ a b c,col_blocked] at odd ⊢
  omega

end Ternary.Nuthatch
