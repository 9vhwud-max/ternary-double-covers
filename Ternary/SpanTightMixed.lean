import Ternary.SpanTightElim
/-! Keep the second minimum payment at every multiple hole. -/
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


private theorem tariff (h : Double L) (w : Five L) (j : Fin d) (x : Window d) :
    allAt j (fun y => (25*emptyAt L y + 20*single L y + 15*multiple L y)*pay L j y) x ≤
      allAt j (fun y => (25*occupied L y + spare L y)*pay L j y + 25*pureBill L j y) x := by
  by_cases g : serves L j x
  · obtain ⟨u,z⟩ := g.2
    have price (v) : 12 ≤ pay L j (put x j v) ∧ pay L j (put x j v) ≤ 60 ∧
        (single L (put x j v)=0 ∨ (single L (put x j v)=1 ∧ pay L j (put x j v)=60)) := by
      have := Refine.price (Refine.weight w (keep g v))
      unfold single; split <;> omega
    by_cases e : spare L (put x j u) < 10
    · have p := (pure_of_small z (keep g u) e).1
      have eq : u=none := (axis_put_self _ _ _).symm.trans p.2.1
      subst u
      have hp (v : Fin 3) : count L (put x j (some v))=2 := by
        simpa only [put_twice] using pos_of_pure p v
      have b := pure_receipts w p
      simp only [sum3,put_twice] at b
      have := price (some 0); have := price (some 1); have := price (some 2)
      have s (v : Fin 3) : single L (put x j (some v))=0 := by
        rcases (by omega : v=0 ∨ v=1 ∨ v=2) with rfl|rfl|rfl <;> omega
      have m := price none
      have f : pureBill L j (put x j none)=actual L j (put x j none) := ite_eq_left p
      simp [allAt,sum4,sum3,f,s,show single L (put x j none)=0 by simp [single,z],
        occupied,emptyAt,hp,z,Nat.add_mul,multiple,p.1.2.2.1]
      omega
    have cost (v) (q : emptyAt L (put x j v)=0) :
        (25*emptyAt L (put x j v) + 20*single L (put x j v) + 15*multiple L (put x j v))*pay L j (put x j v) + 300 ≤
        (25*occupied L (put x j v)+spare L (put x j v))*pay L j (put x j v) +
          25*pureBill L j (put x j v) := by
      have r : occupied L (put x j v)=1 := by unfold emptyAt at q; unfold occupied; split <;> grind
      have w0 : multiple L (put x j v)=0 := by
        unfold multiple;unfold emptyAt at q;split <;> grind
      rw [w0,Nat.mul_zero,Nat.add_zero]
      rcases (price v) with ⟨a,b,t|⟨t,y⟩⟩ <;> simp only [r,t,q,Nat.add_mul] <;> omega
    obtain ⟨b,c,f,_,_,r⟩ := arrange (fun _ => 0) u
    have m := odd_unique h j x g.1.1
    have d0 : emptyAt L (put x j u)=1 := by simp [emptyAt,z]
    rw [allAt,←r,d0] at m
    have := cost b (by omega); have := cost c (by omega); have := cost f (by omega)
    have := Nat.mul_le_mul_right (pay L j (put x j u)) (show 10 ≤ spare L (put x j u) by omega)
    have := price u
    have cost0 : 15*pay L j (put x j u)+15*multiple L (put x j u)*pay L j (put x j u) ≤ 900 := by
      have := Refine.price (Refine.weight w (keep g u))
      unfold multiple; split <;> simp <;> omega
    rw [allAt,allAt,←r,←r,d0,show single L (put x j u)=0 by simp [single,z],
      show occupied L (put x j u)=0 by simp [occupied,z]]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one,Nat.add_mul 25 (15*multiple L (put x j u))]
    omega
  have off (u) : ¬serves L j (put x j u) := fun t => g (by
    simpa only [put_twice,put_back] using keep t (axis x j))
  simp [allAt,sum4,sum3,pay,vote,off]

theorem mixed_reserve (h : Double L) (w : Five L) (s : Island L K a i) :
    250*subtotal K (emptyAt L) + 240*subtotal K (single L) + 180*subtotal K (multiple L) ≤
      300*subtotal K (occupied L) + 7*subtotal K (spare L) := by
  let A j x := K x * ((25*emptyAt L x + 20*single L x + 15*multiple L x)*pay L j x)
  let B j x := K x * ((25*occupied L x + spare L x)*pay L j x + 25*pureBill L j x)
  have row (j) : census 1 1 (A j) ≤ census 1 1 (B j) := by
    apply along_closed s.closed j _ _ _ (tariff h w j)
    intro x n; simp [pay,vote,n]
  have e := sumI_mono row
  rw [←census_sumI 1 1 A,←census_sumI 1 1 B] at e
  have r (x) :
      1250*(K x * emptyAt L x) + 1200*(K x * single L x) + 900*(K x * multiple L x) + sumI (fun j => B j x) ≤
      1500*(K x * occupied L x) + 35*(K x * spare L x) + sumI (fun j => A j x) := by
    by_cases n : K x = 0
    · simp [A,B,n,sumI_zero]
    have y : ∃ j, serves L j x := by
      cases s.connected x n with
      | here => exact ⟨i,s.direction⟩
      | step _ t v => exact ⟨_,keep t v⟩
    have v : sumI (fun j => pay L j x) = 60 := by simpa [reserve,y] using Refine.pooled w x
    have q := account L x
    have one : K x=1 := by have := s.binary x; omega
    unfold spent at q
    simp only [A,B,one,Nat.one_mul,sumI_add,sumI_mul,v]
    omega
  have t := census_mono 1 1 r
  simp only [census_add,census_mul] at t
  unfold subtotal; omega

end Ternary.Active.Refine.Foot.Offset.SpanT
