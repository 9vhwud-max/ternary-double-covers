import Ternary.PrismTightSquare
namespace Ternary.Active.Refine.Foot.Offset.PrismT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

namespace Tight
variable (f : Tight L K a i)
include f

private theorem paid (n : K x ≠ 0) (z : count L x≠0) (g : serves L j x)
    (st : axis x j=none) : 1 ≤ starFee L K x := by
  rw [starFee,show K x=1 by have := f.s.binary x;omega,Nat.one_mul]
  have y := sumI_ge (fun k => starLine L k x) j
  rwa [show starLine L j x=1 by simp [starLine,st,occupied,z,vote,g]] at y

private theorem buddy (m : subtotal K (multiple L)=0)
    (n : K x ≠ 0) (g : serves L j x) (st : axis x j=none)
    (p : serves L k x) (ne : k≠j) :
    ∃ u, u≠axis x k ∧ 1≤starFee L K (put x k u) := by
  obtain ⟨v,z⟩ := p.2
  have nv : K (put x k v) ≠ 0 := by rw [f.s.closed _ _ p];exact n
  have eq := f.hit nv z (keep p v) j
  rw [show component L k j=1 from ite_eq_left (linked p g)] at eq
  let a (u : Cut) := vote L (put x k u) j
  have t : 2 ≤ sum4 a := by
    simp only [Contact.hits,allAt,put_twice] at eq
    unfold a;omega
  obtain ⟨b,c,u,r,l,e⟩ := arrange a (axis x k)
  have d := Refine.unique e
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
  refine ⟨u,Ne.symm d.1.2.2,?_⟩
  rw [←e,show a (axis x k)=1 by simp [a,put_back,vote,g]] at t
  have ju : serves L j (put x k u) := by
    apply Classical.byContradiction;intro no
    have y : a u=0 := ite_eq_right no
    omega
  have nu : K (put x k u) ≠ 0 := by rw [f.s.closed _ _ p];exact n
  have zu : count L (put x k u) ≠ 0 := fun z => ne (High.only f.s m nu z (keep p u) ju)
  exact f.paid nu zu ju (by rw [axis_put_other _ _ _ _ ne,st])

theorem early (m : subtotal K (multiple L)=0) (e : subtotal K (spare L) ≤ 29)
    (n : K x ≠ 0) (z : count L x=0) (g : serves L j x) : axis x j = none := by
  have h := f.h
  have s := f.s
  apply Classical.byContradiction;intro act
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
  have thr := (f.exact y ny).1 pos
  obtain ⟨k,ne,ky⟩ : ∃ k, j ≠ k ∧ serves L k y := by
    apply Classical.byContradiction;intro no
    have u (k) : vote L y k ≤ if k=j then 1 else 0 := by
      by_cases b : k=j
      · rw [ite_eq_left b];unfold vote;split <;> decide
      simp [vote,b,show ¬serves L k y from fun v => no ⟨_,Ne.symm b,v⟩]
    have q := sumI_mono u
    rw [sumI_delta] at q
    unfold crowd at thr;omega
  obtain ⟨l,le,lk,ly⟩ : ∃ l, j ≠ l ∧ l ≠ k ∧ serves L l y := by
    apply Classical.byContradiction;intro no
    have u (l) : vote L y l ≤ (if l=j then 1 else 0) + (if l=k then 1 else 0) := by
      have b : vote L y l ≤ 1 := by unfold vote;split <;> decide
      by_cases e : l=j
      · rw [ite_eq_left e];omega
      by_cases t : l=k
      · rw [ite_eq_left t];omega
      rw [show vote L y l=0 from ite_eq_right (fun v => no ⟨l,Ne.symm e,t,v⟩)];omega
    have q := sumI_mono u
    rw [sumI_add,sumI_delta,sumI_delta] at q
    unfold crowd at thr;omega
  obtain ⟨u,cu,pu⟩ := f.buddy m ny jy sy ky (Ne.symm ne)
  obtain ⟨v,cv,pv⟩ := f.buddy m ny jy sy ly (Ne.symm le)
  let F := starFee L K
  let A t := if t=y then F t else 0
  let B t := if t=y then 0 else F t
  have a : 1 ≤ A y := by simpa [A,F] using f.paid ny pos jy sy
  have u0 : put y k u ≠ y := fun t => cu (by rw [←axis_put_self y k u,t])
  have v0 : put y l v ≠ y := fun t => cv (by rw [←axis_put_self y l v,t])
  have diff : put y k u ≠ put y l v := by
    intro t
    have eq := congrArg (fun w => axis w l) t
    rw [axis_put_other _ _ _ _ (Ne.symm lk),axis_put_self] at eq
    exact cv eq.symm
  have q := HubTight.two diff B
  rw [show B (put y k u)=starFee L K (put y k u) from ite_eq_right u0,
      show B (put y l v)=starFee L K (put y l v) from ite_eq_right v0] at q
  have r := RG.stars h f.w s
  have t : F = fun x => A x+B x := by funext x;unfold A B;split <;> omega
  change 10*census 1 1 F ≤ _ at r
  rw [t,census_add,m] at r
  have := point_lower A y;omega

theorem small (m : subtotal K (multiple L)=0) (e : subtotal K (spare L) ≤ 29) :
    subtotal K (emptyAt L) ≤ 270 := by
  have eq := f.eq
  by_cases b : subtotal K (emptyAt L)<3
  · omega
  obtain ⟨j,t,c⟩ := saturate f.h f.w f.s m (by omega) (by omega)
  have r : Regular L K a i j := ⟨t,fun n z g => f.early m e n z g⟩
  obtain ⟨k,ck⟩ : ∃ k, dims L i j k=1 := by
    apply Classical.byContradiction;intro no
    have zero (k) : dims L i j k=0 := by
      have := dim_bit L i j k
      have : dims L i j k ≠ 1 := fun e => no ⟨k,e⟩
      omega
    have := r.dim_sum
    rw [funext zero,sumI_zero] at this;contradiction
  have := r.small k ck;omega

end Tight
end Ternary.Active.Refine.Foot.Offset.PrismT
