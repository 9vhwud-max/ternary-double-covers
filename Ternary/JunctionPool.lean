import Ternary.JunctionPrice

namespace Ternary.Active.Refine.Foot.Offset.Front.Junction
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {K : Window d → Nat}

/-- A high base tariff leaves twelve units at a hole, irrespective
of its degree. We use the refund only once even at a crossing. -/
noncomputable def high (L : List (Box d)) (x : Window d) :=
  if count L x = 0 ∧ ∃ i, serves L i x ∧ 48 ≤ allAt i (quoteAt L) x then 1 else 0

noncomputable def demand (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if 48 ≤ allAt i (quoteAt L) x then draw L (fun t => ask36 t + 12) i x
  else draw L ask36 i x

theorem lower (L : List (Box d)) (x : Window d) :
    sumI (fun i => draw L ask36 i x) + 12 * high L x ≤ sumI (fun i => demand L i x) := by
  unfold high
  have ge (i) : draw L ask36 i x ≤ demand L i x := by
    unfold demand draw
    split <;> split <;> simp [Nat.add_mul]
  split
  · rename_i a
    obtain ⟨z,i,s,h⟩ := a
    have t (j) : draw L ask36 j x + 12 * (if j=i then 1 else 0) ≤ demand L j x := by
      by_cases e : j=i
      · subst j; simp [demand,h,draw,z,vote,s]
      simpa [e] using ge j
    have := sumI_mono t
    rw [sumI_add,sumI_mul,sumI_delta] at this
    exact this
  simpa using sumI_mono ge

theorem onLine (h : Double L) (w : Five L) (s : serves L i x) (z : count L x=0) :
    allAt i (demand L i) x ≤ allAt i (give L (net L) 3 (backing L) i) x := by
  by_cases hi : 48 ≤ allAt i (quoteAt L) x
  · have e : allAt i (demand L i) x =
        allAt i (draw L (fun t => ask36 t + 12) i) x := by
      simp only [demand,allAt,sum4,sum3,put_twice] at hi ⊢
      simp only [hi,ite_true]
    rw [e]
    apply charge h s z _ _ _ _ (stable L i x)
    obtain ⟨p,q,v,g,_,_,_,_,_,_,_,_,_,t,r⟩ := data h w s z
    rw [r]
    have nr : ¬ Red L i x := fun b => (Nat.not_lt_of_ge hi) (Nat.lt_trans b.2 (by decide))
    have ng : ¬ Gold L i x := fun b => nr b.1
    have nb : ¬ Bridge L i x := fun b => ng b.1
    simp only [net,pay36,discount,nr,ng,nb,ite_false,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    unfold ask36;split <;> (try split) <;> omega
  have e : allAt i (demand L i) x = allAt i (draw L ask36 i) x := by
    simp only [demand,allAt,sum4,sum3,put_twice] at hi ⊢
    simp only [hi,ite_false]
  rw [e]; exact net36 h w s z

theorem pooled (h : Double L) (w : Five L) (cl : ClosedOn L K) :
    subtotal K (fun x => sumI fun i => demand L i x) ≤
      subtotal K (fun x => sumI fun i => give L (net L) 3 (backing L) i x) := by
  let F := give L (net L) 3 (backing L)
  have zero (j : Fin d) (y : Window d) (no : ¬serves L j y) : demand L j y = 0 := by
    simp [demand,draw,vote,no]
  have each (i : Fin d) (x : Window d) :
      allAt i (demand L i) x ≤ allAt i (F i) x := by
    by_cases s : serves L i x
    · obtain ⟨u,r⟩ := s.2
      simpa only [allAt,put_twice] using onLine h w (keep s u) r
    have n (u) : ¬serves L i (put x i u) := fun t =>
      s (by simpa only [put_twice,put_back] using keep t (axis x i))
    simp [allAt,sum4,sum3,zero _ _ (n _)]
  have part (i) : subtotal K (demand L i) ≤ subtotal K (F i) :=
    along_closed cl i _ _ (zero i) (each i)
  have cv (f : Return d) : subtotal K (fun x => sumI fun i => f i x) =
      sumI fun i => subtotal K (f i) := by
    simp only [subtotal,←sumI_mul]
    exact census_sumI 1 1 (fun i x => K x * f i x)
  rw [cv (demand L),cv (give L (net L) 3 (backing L))]
  exact sumI_mono part

end Ternary.Active.Refine.Foot.Offset.Front.Junction
