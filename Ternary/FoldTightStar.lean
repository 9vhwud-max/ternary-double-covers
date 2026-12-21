import Ternary.SpanTightFinal
/-! With ten spare units and no single positives, late holes must still be stars. -/
namespace Ternary.Active.Refine.Foot.Offset.FoldT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem early (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (e : subtotal K (spare L) ≤ 11)
    (ss : subtotal K (single L)=0)
    (n : K x ≠ 0) (z : count L x=0) (g : serves L j x) : axis x j = none := by
  apply Classical.byContradiction;intro act
  have exp : 10 ≤ spare L x := Nat.le_of_not_lt fun lo => act (pure_of_small z g lo).1.2.1
  let y := put x j none
  have ny : K y ≠ 0 := by unfold y;rw [s.closed _ _ g];exact n
  have jy : serves L j y := keep g none
  have sy : axis y j = none := axis_put_self _ _ _
  have pos : count L y ≠ 0 := by
    intro v
    have t := odd_unique h j x g.1.1
    have p := z
    rw [←put_back x j] at p
    have a0 : emptyAt L (put x j none) = 1 := ite_eq_left v
    have b0 : emptyAt L (put x j (axis x j)) = 1 := ite_eq_left p
    rw [allAt,sum4,sum3,a0] at t
    cases eq : axis x j with
    | none => contradiction
    | some r =>
      rw [eq] at b0
      rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨k,ne,ky⟩ : ∃ k, j ≠ k ∧ serves L k y := by
    apply Classical.byContradiction;intro no
    have u (k) : vote L y k ≤ if k=j then 1 else 0 := by
      by_cases b : k=j
      · rw [ite_eq_left b];unfold vote;split <;> decide
      simp [vote,b,show ¬serves L k y from fun v => no ⟨_,Ne.symm b,v⟩]
    have q := sumI_mono u
    rw [sumI_delta] at q
    have l : single L y=1 := ite_eq_left ⟨Nat.pos_of_ne_zero pos,q⟩
    have v := point_lower (fun y => K y * single L y) y
    change _ ≤ subtotal K (single L) at v
    rw [ss,l] at v;omega
  obtain ⟨u,b⟩ := ky.2
  have diff : put y k u ≠ x := by
    intro q
    have r := congrArg (fun v => axis v j) q
    simp [axis_put_other _ _ _ _ (Ne.symm ne),sy] at r
    exact act r.symm
  have nz : K (put y k u) ≠ 0 := by rw [s.closed _ _ ky];exact ny
  have p := HubTight.pair s nz n diff (spare L)
  obtain ⟨pure,cost⟩ := pure_of_small b (keep ky _) (by omega)
  have r : u=none := (axis_put_self _ _ _).symm.trans pure.2.1
  subst u
  have top : Contact.edge L K k y ≠ 0 := by
    have l : axis y k ≠ none := fun u => pos (by rwa [←u,put_back] at b)
    rw [Contact.edge,ite_eq_right l,mark,ite_eq_left ⟨nz,pure,by omega⟩]
    decide
  have off : ¬base L i a y := by
    intro q
    have r := (fixed_outside s.direction (s.connected y ny)).2 j jy
    have c : component L i j=1 := ite_eq_left (same_component r.symm)
    have bad := q j
    simp [c,sy] at bad
  let f t := starFee L K t * Contact.edge L K k t
  have t : 2 ≤ allAt k f y := transfer w s top off
  have cap (q) : f q ≤ starFee L K q := by
    by_cases b : Contact.edge L K k q=0
    · simp [f,b]
    simp [f,(top_edge s b).2.2.2.2.2]
  have r := point_lower (fun x => if axis x k = none then allAt k f x else 0) (put y k none)
  rw [pin,axis_put_self,ite_eq_left rfl] at r
  have rt : allAt k f (put y k none) = allAt k f y := by simp [allAt,put_twice]
  rw [rt] at r
  have := census_mono 1 1 cap
  have := stars h w s
  omega

end Ternary.Active.Refine.Foot.Offset.FoldT
