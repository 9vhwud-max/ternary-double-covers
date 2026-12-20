import Ternary.FiberRatio

/-! When the pure line bill exceeds eight, every competitor uses
both parity slots. This also fixes the degrees at the three letters. -/
namespace Ternary.Active.Refine.Foot.Offset.SoloLine
open Chart Lower Corner
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}

private theorem arithmetic : ∀ a b c : Fin 5,
    let u := a.val+1
    let v := b.val+1
    let w := c.val+1
    u+v+w ≤ 11 → 60/u+60/v+60/w ≤ 51 →
    (u=3 ∧ v=4 ∧ w=4) ∨ (v=3 ∧ u=4 ∧ w=4) ∨ (w=3 ∧ u=4 ∧ v=4) := by decide

theorem triple344 (w : Five L) (p : pure L i x) (a : 9 ≤ actual L i x) :
    ∃ b c f : Fin 3, Triple b c f ∧ crowd L (put x i (some b)) = 3 ∧
      crowd L (put x i (some c)) = 4 ∧ crowd L (put x i (some f)) = 4 := by
  have h := Refine.pressure x p.1.1 p.1.2.1
  have h0 : put x i none = x := by rw [←p.2.1,put_back]
  rw [allAt,sum4,sum3,h0,p.1.2.2.1,p.1.2.2.2.1] at h
  have u := Refine.weight w (keep p.1.1 (some 0))
  have v := Refine.weight w (keep p.1.1 (some 1))
  have z := Refine.weight w (keep p.1.1 (some 2))
  rw [actual,sum3,u.1,v.1,z.1] at a
  have t := arithmetic ⟨crowd L (put x i (some 0))-1,by omega⟩
    ⟨crowd L (put x i (some 1))-1,by omega⟩ ⟨crowd L (put x i (some 2))-1,by omega⟩
  simp only [Nat.sub_add_cancel u.2.1,Nat.sub_add_cancel v.2.1,Nat.sub_add_cancel z.2.1] at t
  rcases t (by omega) (by omega) with b|b|b
  · exact ⟨0,1,2,by unfold Triple; decide,b⟩
  · exact ⟨1,0,2,by unfold Triple; decide,b⟩
  · exact ⟨2,0,1,by unfold Triple; decide,b⟩

theorem twice (w : Five L) (p : pure L i x) (a : 9 ≤ actual L i x)
    (ij : i ≠ j) (eq : rank L i = rank L j) {b c f : Fin 3} (t : Triple b c f) :
    vote L (put x i (some b)) j + vote L (put x i (some c)) j +
    vote L (put x i (some f)) j = 2 := by
  obtain ⟨r,s,u,tr,hr,hs,hu⟩ := triple344 w p a
  have h0 : put x i none = x := by rw [←p.2.1,put_back]
  have total : allAt i (crowd L) x = 12 := by
    rw [allAt,reorder tr,h0,p.1.2.2.1,hr,hs,hu]
  have pr := voice x p.1.1 p.1.2.1
  have full : allAt i (fun v => vote L v j) x = 4*vote L x j + 2*rival L i x j := by
    apply Nat.le_antisymm (pr j)
    apply Nat.le_of_not_lt; intro short
    have m (k) : allAt i (fun v => vote L v k) x + (if k=j then 1 else 0) ≤
        4*vote L x k + 2*rival L i x k := by
      by_cases e : k=j
      · subst k; simpa using Nat.succ_le_of_lt short
      simpa [e] using pr k
    have n := sumI_mono m
    rw [sumI_add,sumI_delta,sumI_add,sumI_mul,sumI_mul,p.1.2.2.2.1] at n
    change sumI _ + 1 ≤ 4*crowd L x + 2*4 at n
    rw [p.1.2.2.1] at n
    simp only [allAt,sum4,sum3,crowd,sumI_add] at n total
    omega
  have off : vote L x j = 0 := ite_eq_right (fun y => ij (p.2.2 j y.1.1).symm)
  obtain ⟨even,q⟩ := rivalry w p.1 ij (same_component eq)
  have on : rival L i x j = 1 := ite_eq_left ⟨(same_component eq).2,even,q⟩
  rw [allAt,reorder t,h0,off,on] at full
  omega

theorem pairfill {y : Window d} (w : Five L) (hx : crowd L x = 4) (hy : crowd L y = 3)
    (u : serves L i x) (v : serves L i y) :
    ∃ j, i ≠ j ∧ serves L j x ∧ serves L j y := by
  apply Classical.byContradiction; intro no
  have q (j) : vote L x j + vote L y j ≤ component L i j + (if j=i then 1 else 0) := by
    by_cases a : serves L j x
    · by_cases b : serves L j y
      · have t : j=i := Classical.byContradiction fun e => no ⟨j,Ne.symm e,a,b⟩
        rw [ite_eq_left t]; simp [vote,a,b,component,linked u a]
      simp [vote,a,b,component,linked u a]
    by_cases b : serves L j y
    · simp [vote,a,b,component,linked v b]
    simp [vote,a,b]
  have t := sumI_mono q
  rw [sumI_add,sumI_add,sumI_delta] at t
  have := w i
  unfold crowd at hx hy
  omega

end Ternary.Active.Refine.Foot.Offset.SoloLine
