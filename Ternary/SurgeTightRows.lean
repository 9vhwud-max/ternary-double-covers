import Ternary.SurgeTightCode
namespace Ternary.Active.Refine.Foot.Offset.SurgeT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem noRows (f : FoldT.Saturated L K a i j)
    (small : subtotal K (spare L) < 40) : lines L K j ≠ 52 := by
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
  have test (k) (ne : k ≠ j) (ck : component L i k=1) (x) (v : allAt k q x ≠ 0) : allAt k q x = 2 := by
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
  let pay x := if axis x j = none then allAt j (starFee L K) x else 0
  have price (x l) (ln : l ≠ j) (cl : component L i l=1) (sl : axis x l=none) :
      2*q x ≤ pay x := by
    by_cases v : q x=0
    · omega
    have n : K x ≠ 0 := fun m => v (by simp [q,g,m])
    have sj : axis x j = none := Classical.byContradiction fun m => v (by simp [q,m])
    have b : serves L j x := Classical.byContradiction fun m => v (by simp [q,g,vote,m])
    unfold pay
    rw [ite_eq_left sj]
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
  have ord (x) (v : q x≠0) (l) (al : A l=1) : axis x l ≠ none := by
    intro sl
    have ln : l≠j := by intro e;subst l;simp [A,dims] at al
    have cl : component L i l=1 := by simpa [A,dims,ln] using al
    obtain ⟨k,ne,ak⟩ : ∃ k, k≠l ∧ A k=1 := by
      apply Classical.byContradiction;intro no
      have e (k) : A k ≤ if k=l then 1 else 0 := by
        have t : A k ≤ 1 := dim_bit _ _ _ _
        by_cases p : k=l
        · rw [ite_eq_left p];exact t
        have : A k≠1 := fun z => no ⟨k,p,z⟩
        omega
      have y := sumI_mono e;rw [cnt,sumI_delta] at y;omega
    have kn : k ≠ j := by intro e;subst k;simp [A,dims] at ak
    have ck : component L i k=1 := by simpa [A,dims,kn] using ak
    have y := test k kn ck x (by
      have y := Adapt.all_ge k q x (axis x k);rw [put_back] at y;omega)
    have b (u) := price (put x k u) l ln cl (by rw [axis_put_other _ _ _ _ ne,sl])
    have r : 2*allAt k q x ≤ allAt k pay x := by
      simp only [allAt,sum4,sum3]
      have := b none;have := b (some 0);have := b (some 1);have := b (some 2);omega
    have p := point_lower (fun t => if axis t k = none then allAt k pay t else 0) (put x k none)
    rw [pin,axis_put_self,ite_eq_left rfl] at p
    rw [show allAt k pay (put x k none) = allAt k pay x by simp [allAt,put_twice]] at p
    unfold pay at p
    rw [pin] at p
    change allAt k pay x ≤ _ at p
    have t := RG.stars f.h f.w f.s
    rw [f.m] at t;omega
  rw [←row]
  refine forbidden A B (dim_bit _ _ _) cnt q ?_ ?_ ?_
  · intro x
    have := f.s.binary x
    unfold q g vote;(repeat' split) <;> simp <;> omega
  · intro x v l
    have n : K x ≠ 0 := fun m => v (by simp [q,g,m])
    have sj : axis x j = none := Classical.byContradiction fun m => v (by simp [q,m])
    by_cases e : l=j
    · subst l;simp [A,B,dims,fix,sj]
    by_cases c : component L i l=0
    · simp [A,B,dims,fix,e,c,f.s.fixed x n l c]
    have bit : component L i l=1 := by unfold component at c ⊢;split <;> grind
    have al : A l=1 := by simp [A,dims,e,bit]
    simp [al,ord x v l al]
  intro k p x
  have ne : k≠j := by intro e; subst k;simp [A,dims] at p
  have ck : component L i k=1 := by simpa [A,dims,ne] using p
  by_cases t : allAt k q x = 0
  · exact Or.inl t
  exact Or.inr (test k ne ck x t)

theorem skip (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (small : subtotal K (spare L)<40)
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+6*subtotal K (single L)+4) :
    subtotal K (emptyAt L) ≠ 260 := by
  intro z
  obtain ⟨j,f,t⟩ := saturate h w s m (by omega) tight
  exact noRows f small (by omega)

end Ternary.Active.Refine.Foot.Offset.SurgeT
