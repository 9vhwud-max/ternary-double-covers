import Ternary.BeaconTightCost
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


open SurgeT

private theorem away (f : FoldT.Saturated L K a i j)
    (small : subtotal K (spare L)<40)
    (sn : K x≠0) (sg : serves L j x) (ne : k≠j) (ck : component L i k=1) :
    axis x k≠none := by
  let g (x) := K x * vote L x j
  let q (x) := if axis x j=none then g x else 0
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

  have u : q (put x j none)≠0 := by simp [q,g,axis_put_self,vote,keep sg,f.s.closed _ _ sg,sn]
  have p := ord _ u k (by simp [A,dims,ne,ck])
  rwa [axis_put_other _ _ _ _ (Ne.symm ne)] at p

theorem early230 (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (e : subtotal K (spare L)<40)
    (ss : subtotal K (single L)=0) (big : subtotal K (emptyAt L)=230)
    (t : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+4)
    (n : K x ≠ 0) (z : count L x=0) (g : serves L j x) : axis x j = none := by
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

  obtain ⟨l,f,free,_⟩ := budget h w s m (fun u => if u=j then 1 else 0)
    (by rw [sumI_delta];omega) 23 (by omega) (by decide)
  have nl : j≠l := by intro h;subst l;simp at free
  have cj : component L i j=1 := ite_eq_left (same_component
    ((fixed_outside s.direction (s.connected _ ny)).2 j jy).symm)
  by_cases eq : k=l
  · subst l;exact away f e ny ky nl cj sy
  have ck : component L i k=1 := ite_eq_left (same_component
    ((fixed_outside s.direction (s.connected _ ny)).2 k ky).symm)
  obtain ⟨u,a⟩ := SpanT.cross (f.back k eq ck y ny ky)
  have p := away f e (by rw [s.closed _ _ ky];exact ny) a nl cj
  rw [axis_put_other _ _ _ _ (Ne.symm ne)] at p
  exact p sy

theorem limit48 (f : Regular L K a i j) (l : 24 ≤ lines L K j) (u : lines L K j ≤ 48)
    (low : 6*subtotal K (occupied L) ≤ 25*lines L K j+8) : False := by
  have t := capacity _ f.dim_sum (dim_bit _ _ _) _ l (vac L K a i j) (by
    intro x;unfold vac grid;(repeat' split) <;> decide) f.small
  have b := f.many
  have ht : census 1 1 (vac L K a i j) ≤ 45 := by
    obtain ⟨k,e⟩ : ∃ k, dims L i j k=1 := by
      apply Classical.byContradiction; intro no
      have zero (k) : dims L i j k=0 := by
        have := dim_bit L i j k
        have : dims L i j k ≠ 1 := fun e => no ⟨k,e⟩;omega
      have := f.dim_sum;rw [funext zero,sumI_zero] at this;contradiction
    have := f.small k e;omega
  have c : ∀ u v : Fin 49, u.val ≤ 45 → 24 ≤ v.val →
      16*u.val + 8*v.val ≤ 432 + 2*SurgeT.C u.val → 12*u.val + 19*v.val < 964 := by decide +kernel
  have := c ⟨census 1 1 (vac L K a i j),by omega⟩ ⟨lines L K j,by omega⟩ ht l t
  change 12*census 1 1 (vac L K a i j) + 19*lines L K j < 964 at this
  omega


theorem skip230 (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (e : subtotal K (spare L)<40)
    (ss : subtotal K (single L)=0)
    (t : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+4) :
    subtotal K (emptyAt L)≠230 := by
  intro big
  obtain ⟨j,f,q⟩ := FoldT.saturate h w s m (by omega) (by omega)
  have r : Regular L K a i j := ⟨f,fun n z g => early230 h w s m e ss big t n z g⟩
  exact limit48 r (by omega) (by omega) (by omega)

theorem skip240 (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (late : subtotal K (lateHole L)=0)
    (t : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+6*subtotal K (single L)+8)
    (low : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+16) :
    subtotal K (emptyAt L)≠240 := by
  intro big
  obtain ⟨j,f,_,q,_⟩ := budget h w s m (fun _ => 0)
    (by rw [sumI_zero];omega) 24 (by omega) (by decide)
  have r : Regular L K a i j := ⟨f,fun n z g => High.star h s m late n z g⟩
  exact limit48 r (by omega) (by omega) (by omega)

end Ternary.Active.Refine.Foot.Offset.BeaconT
