import Ternary.ContactGainFinal
/-! Round only after crediting each island for its tied holes.
Later-rank holes and single positives may still be on different islands. -/
namespace Ternary.Active.Refine.Foot.Offset.RG
open Chart Lower Corner Cascade Toll Toll.Contact
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


noncomputable def extraBill (L : List (Box d)) (j : Fin d) (x : Window d) :=
  (5+2*single L x)*pay L j x + 30*multiple L x*vote L x j

private theorem adjusted (h : Double L) (w : Five L) (j : Fin d) (x : Window d) :
    allAt j (extraBill L j) x ≤
      allAt j (fun y => 5 * (count L y * pay L j y + Offset.bill L j y)) x := by
  by_cases p : serves L j x
  · by_cases a : ∃ u, multiple L (put x j u) ≠ 0
    · obtain ⟨u,t⟩ := a
      have hi (v) := keep p v
      have eq : count L (put x j u)=0 ∧ 2 ≤ crowd L (put x j u) := by
        unfold multiple at t; split at t <;> grind
      have e : extraBill L j (put x j u) ≤ 180 := by
        have z := Refine.price (Refine.weight w (hi u))
        have b := eq.2
        simp [extraBill,eq.1,single,multiple,b,vote,hi]
        omega
      have q (v) (z : count L (put x j v) ≠ 0) :
          extraBill L j (put x j v) + 60 ≤
            5*(count L (put x j v) * pay L j (put x j v) + Offset.bill L j (put x j v)) := by
        let y := put x j v
        have g : count L y % 4 + 2 * carry L y = 2 := carry_formula h y
        have z2 : 2 ≤ count L y := by unfold y at *; omega
        have nz := Nat.mul_le_mul_right (pay L j y) z2
        have t := Refine.price (Refine.weight w (hi v))
        unfold y at *
        simp only [extraBill,multiple,z,false_and,ite_false,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
        unfold single; split <;> omega
      obtain ⟨b,c,f,_,_,r⟩ := arrange (fun _ => 0) u
      have n := odd_unique h j x p.1.1
      rw [allAt,←r,show emptyAt L (put x j u)=1 by simp [emptyAt,eq.1]] at n
      have nz (v) (k : emptyAt L (put x j v)=0) : count L (put x j v) ≠ 0 := by
        unfold emptyAt at k; split at k <;> grind
      have := q b (nz _ (by omega)); have := q c (nz _ (by omega)); have := q f (nz _ (by omega))
      rw [allAt,allAt,←r,←r]; omega
    have o (u) : multiple L (put x j u)=0 := Classical.byContradiction fun b => a ⟨u,b⟩
    have e := billed_line h w j x
    simp only [allAt,sum4,sum3,extraBill,o,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.mul_add] at e ⊢
    omega
  have o (u) : ¬serves L j (put x j u) := fun t => p (by
    simpa only [put_twice,put_back] using keep t (axis x j))
  simp [allAt,sum4,sum3,extraBill,pay,vote,o]

noncomputable def lateHole (L : List (Box d)) (x : Window d) := emptyAt L x * late L x

theorem residual (h : Double L) (w : Five L) (s : Island L K a i) :
    60*census 1 1 K + 24*subtotal K (single L) + 12*subtotal K (multiple L) +
      subtotal K (spare L) ≤
    60*subtotal K (count L) + 10*subtotal K (emptyAt L) + 10*subtotal K (lateHole L) := by
  let A j x := K x * extraBill L j x
  let B j x := K x * (5 * (count L x * pay L j x + Offset.bill L j x))
  have row (j) : census 1 1 (A j) ≤ census 1 1 (B j) := by
    apply along_closed s.closed j _ _ _ (adjusted h w j)
    intro x n; simp [extraBill,pay,vote,n]
  have e := sumI_mono row
  rw [←census_sumI 1 1 A,←census_sumI 1 1 B] at e
  have r (x) :
      300*K x + 120*(K x * single L x) + 60*(K x * multiple L x) + 5*(K x * spare L x)
        + sumI (fun j => B j x) ≤
      300*(K x * count L x) + 50*(K x * emptyAt L x) + 50*(K x * lateHole L x)
        + sumI (fun j => A j x) := by
    by_cases n : K x = 0
    · simp [A,B,n,sumI_zero]
    have one : K x=1 := by have := s.binary x; omega
    have y : ∃ j, serves L j x := by
      cases s.connected x n with
      | here => exact ⟨i,s.direction⟩
      | step _ t v => exact ⟨_,keep t v⟩
    have v : sumI (fun j => pay L j x) = 60 := by simpa [reserve,y] using Refine.pooled w x
    have q := account L x
    have t := split_bill h w x
    have b : 60 * multiple L x ≤ 30 * multiple L x * sumI (vote L x) := by
      change _ ≤ _ * crowd L x
      unfold multiple; split <;> simp <;> omega
    have u : occupied L x * late L x + lateHole L x = late L x := by
      unfold lateHole emptyAt occupied; split <;> simp
    unfold spent at q
    simp only [A,B,one,Nat.one_mul,extraBill,sumI_add,sumI_mul,v]
    omega
  have t := census_mono 1 1 r
  simp only [census_add,census_mul] at t
  unfold subtotal; omega

end Ternary.Active.Refine.Foot.Offset.RG
