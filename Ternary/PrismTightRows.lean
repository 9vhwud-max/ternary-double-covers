import Ternary.PrismTightStars
namespace Ternary.Active.Refine.Foot.Offset.PrismT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem limited (f : FoldT.Saturated L K a i j) :
    20*lines L K j ≤ 1080 + subtotal K (spare L) := by
  obtain ⟨k,ne,ck⟩ : ∃ k, k≠j ∧ component L i k = 1 := by
    apply Classical.byContradiction;intro no
    have one (k) : component L i k ≤ if k=j then 1 else 0 := by
      by_cases e : k=j
      · subst k;simp [f.cj]
      have : component L i k ≠ 1 := fun v => no ⟨k,e,v⟩
      have h : component L i k ≤ 1 := by unfold component;split <;> decide
      omega
    have t := sumI_mono one
    rw [sumI_delta,f.five] at t;omega
  let g (x) := K x * vote L x j
  let q (x) := if axis x j=none then g x else 0
  have row : census 1 1 q = lines L K j := by
    have r := returns f.h f.s j j
    have diag (x) : holeAt L K j x * Contact.hits L j j x = 4 * holeAt L K j x := by
      by_cases t : serves L j x
      · rw [show Contact.hits L j j x=4 by simp [Contact.hits,allAt,sum4,sum3,vote,keep t]]
        omega
      simp [holeAt,vote,t]
    have r0 (x) : K x * vote L x j * vote L x j = g x := by
      simp only [g,vote];split <;> simp
    rw [subtotal,funext diag,census_mul,funext r0] at r
    have p := pin g j
    have u (x) : (if axis x j=none then allAt j g x else 0) = 4*q x := by
      have e (a) : g (put x j a) = g x := by
        by_cases b : serves L j x
        · simp [g,f.s.closed x j b,vote,b,keep b]
        have v : ¬serves L j (put x j a) := fun t => b (by
          simpa only [put_twice,put_back] using keep t (axis x j))
        simp [g,vote,v,b]
      simp only [allAt,sum4,sum3,e,q]
      split <;> omega
    rw [funext u,census_mul] at p
    unfold lines;omega
  have test (x) (v : allAt k q x ≠ 0) : allAt k q x = 2 := by
    obtain ⟨t,m⟩ := any_nonzero _ _ _ v
    let y := put x k t
    have n : K y ≠ 0 := by intro c; unfold y at c; simp [q,g,c] at m
    have p : axis y j = none := by
      apply Classical.byContradiction;intro c;unfold y at c;simp [q,c] at m
    have b : serves L j y := by
      apply Classical.byContradiction;intro c;unfold y at c;simp [q,g,vote,c] at m
    obtain ⟨u,z⟩ := SpanT.cross (f.there k ne ck y n b)
    have ny : K (put y j u) ≠ 0 := by rw [f.s.closed _ _ b];exact n
    have hits := f.back k ne ck _ ny z
    have part (a) : vote L (put (put y j u) k a) j = q (put y k a) := by
      have nx : K (put (put y j u) k a) ≠ 0 := by rw [f.s.closed _ _ z];exact ny
      rw [put_comm _ _ _ _ _ (Ne.symm ne)] at nx ⊢
      by_cases b' : serves L j (put y k a)
      · rw [f.s.closed _ _ b'] at nx
        simp [q,g,vote,b',keep b',axis_put_other _ _ _ _ ne,p,
          show K (put y k a)=1 by have := f.s.binary (put y k a);omega]
      have e : ¬serves L j (put (put y k a) j u) := fun t => b' (by
        simpa only [put_twice,put_back] using keep t (axis (put y k a) j))
      simp [q,g,vote,e,b']
    simp only [Contact.hits,allAt,sum4,sum3,part] at hits
    simp only [y,put_twice] at hits
    exact hits
  let A := dims L i j
  let B := fix a j
  have cnt : sumI A=4 := by
    have v (l) : A l + (if l=j then 1 else 0) = component L i l := by
      by_cases e : l=j
      · subst l;simp [A,dims,f.cj]
      simp [A,dims,e]
    have t := congrArg sumI (funext v)
    rw [sumI_add,sumI_delta,f.five] at t;omega
  have space : census 1 1 (grid A B) = 81 := by
    rw [volume _ _ (dim_bit _ _ _),cnt]
  let good x := q x * grid A B x
  have plane (x) : 3*allAt k good x ≤ 2*allAt k (grid A B) x := by
    by_cases h : allAt k good x=0
    · omega
    obtain ⟨t,v⟩ := any_nonzero good k x h
    have g0 : q (put x k t) ≠ 0 := fun p => v (by simp [good,p])
    have area : SpanT.area A B (put x k t) := by
      apply Classical.byContradiction;intro no
      simp [good,grid,no] at v
    have : 3 ≤ allAt k (grid A B) x := room (show A k=1 by simp [A,dims,ne,ck]) area
    have d0 := test x (by
      have := Adapt.all_ge k q x t;omega)
    have b (u) : good (put x k u) ≤ q (put x k u) := by
      unfold good grid;split <;> simp
    have v := Nat.add_le_add (b none) (Nat.add_le_add (Nat.add_le_add (b (some 0)) (b (some 1))) (b (some 2)))
    change allAt k good x ≤ allAt k q x at v
    omega
  have p := census_mono 1 1 plane
  rw [census_mul,average,census_mul,average,space] at p
  have price (x) : 2*q x ≤ 2*good x +
      (if axis x j = none then allAt j (starFee L K) x else 0) := by
    by_cases v : q x=0
    · omega
    have n : K x ≠ 0 := fun m => v (by simp [q,g,m])
    have sj : axis x j = none := Classical.byContradiction fun m => v (by simp [q,m])
    have b : serves L j x := Classical.byContradiction fun m => v (by simp [q,g,vote,m])
    rw [ite_eq_left sj]
    by_cases z : SpanT.area A B x
    · simp [good,grid,z]
    obtain ⟨l,ln,cl,sl⟩ : ∃ l, l ≠ j ∧ component L i l=1 ∧ axis x l=none := by
      apply Classical.byContradiction;intro no
      apply z
      intro l
      by_cases e : l=j
      · subst l;simp [A,B,dims,fix,sj]
      by_cases c : component L i l=0
      · simp [A,B,dims,fix,e,c,f.s.fixed x n l c]
      have bit : component L i l=1 := by unfold component at c ⊢;split <;> grind
      simp [A,dims,e,bit,show axis x l ≠ none from fun t => no ⟨l,e,bit,t⟩]
    have t (u) : vote L (put x j u) l ≤ starFee L K (put x j u) := by
      by_cases e : serves L l (put x j u)
      · have y : K (put x j u) = 1 := by rw [f.s.closed _ _ b];have := f.s.binary x;omega
        have pos : count L (put x j u) ≠ 0 :=
          fun r => ln (High.only f.s f.m (by omega) r e (keep b u))
        rw [starFee,y,Nat.one_mul]
        apply Nat.le_trans _ (sumI_ge _ l)
        simp [starLine,axis_put_other _ _ _ _ (Ne.symm ln),sl,occupied,pos]
      simp [vote,e]
    have hits := f.there l ln cl x n b
    have r := Nat.add_le_add (t none) (Nat.add_le_add (Nat.add_le_add (t (some 0)) (t (some 1))) (t (some 2)))
    change Contact.hits L j l x ≤ allAt j (starFee L K) x at r
    have one : q x = 1 := by simp [q,g,sj,vote,b,show K x=1 by have := f.s.binary x;omega]
    omega
  have v := census_mono 1 1 price
  rw [census_mul,row,census_add,census_mul,pin] at v
  have t := RG.stars f.h f.w f.s
  rw [f.m] at t;omega

theorem cap (h : Double L) (w : Five L) (s : Island L K a i) (m : subtotal K (multiple L)=0)
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+6*subtotal K (single L)+4) :
    4*subtotal K (emptyAt L) ≤ 1080 + subtotal K (spare L) := by
  by_cases b : subtotal K (emptyAt L)<3
  · omega
  obtain ⟨j,f,v⟩ := saturate h w s m (by omega) tight
  have := limited f;omega

end Ternary.Active.Refine.Foot.Offset.PrismT
