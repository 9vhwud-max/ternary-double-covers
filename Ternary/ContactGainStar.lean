import Ternary.ContactGainFlow
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem star (w : Five L) (s : Island L K a i) (g : edge L K j x ≠ 0)
    (b : ¬ base L i a x) : 2 ≤ allAt j (F L K) x := by
  obtain ⟨n,u,p,r,_⟩ := top_edge s g
  obtain ⟨k,ck,sk⟩ : ∃ k, component L i k ≠ 0 ∧ axis x k = none := by
    apply Classical.byContradiction; intro no
    apply b; intro k; split
    · exact s.fixed x (by omega) k (by assumption)
    exact fun z => no ⟨k,by assumption,z⟩
  have jk : j ≠ k := by intro eq; subst k; contradiction
  have rk := (relation s g).1.trans (rank_eq ck)
  have two := SoloLine.twice w p.1 p.2 jk rk (b:=0) (c:=1) (f:=2) (by unfold Triple; decide)
  simp only [put_twice] at two
  have c (z : Fin 3) :
      vote L (put x j (some z)) k ≤ F L K (put x j (some z)) := by
    let y := put x j (some z)
    have vz : edge L K k y = 0 := by simp [edge,y,axis_put_other _ _ _ _ jk,sk]
    have my : K y * occupied L y = 1 := by
      have m := pos_of_pure p.1 z
      rw [put_twice] at m
      simp [y,s.closed _ _ u,n,occupied,m]
    have cap (l) : edge L K l y + vote L y k * (if l=k then 1 else 0) ≤
        K y * occupied L y * vote L y l := by
      by_cases e : l=k
      · subst l; simp [my,vz]
      simpa [e] using clip s y l
    have f := sumI_mono cap
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,Nat.mul_one] at f
    change V L K y + vote L y k ≤ K y * occupied L y * crowd L y at f
    rw [←total s y] at f; exact Nat.le_of_add_le_add_left f
  have := c 0; have := c 1; have := c 2
  rw [allAt,sum4,sum3]; omega

theorem broad (h : Double L) (w : Five L) (s : Island L K a i) :
    2*subtotal K (emptyAt L) ≤ 583 + 13*subtotal K (spare L) := by
  let H (j : Fin d) (x) := component L i j * allAt j (F L K) x
  have row (x) : W L K x ≤ 12*omegaV L i a x + 2*sumI (fun j => H j x) := by
    by_cases b : base L i a x
    · rw [omegaV,ite_eq_left b,Nat.mul_one]; have := budget w s x; omega
    have t (j) : 2*edge L K j x ≤ H j x := by
      by_cases p : edge L K j x=0
      · simp [p]
      rw [show H j x = allAt j (F L K) x by simp [H,(relation s p).2.1],(top_edge s p).2.2.2.2.2]
      exact star w s p b
    have a := sumI_mono t
    rw [sumI_mul] at a; change 2*V L K x ≤ _ at a
    have := budget w s x; omega
  have e := census_mono 1 1 row
  rw [census_add,census_mul,census_mul,census_sumI 1 1 H,(tally (K:=K) w).2] at e
  have q := sumI_mono (fun j => Nat.le_of_eq (show census 1 1 (H j) =
      (4*census 1 1 (F L K)) * component L i j by
        unfold H; rw [census_mul,average,Nat.mul_comm]))
  rw [sumI_mul] at q
  have z := Nat.le_trans q (Nat.mul_le_mul_left _ (w i))
  have := vol a w i
  have := defect h w s; omega

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
