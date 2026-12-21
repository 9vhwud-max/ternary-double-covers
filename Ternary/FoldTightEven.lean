import Ternary.FoldTightContact
namespace Ternary.Active.Refine.Foot.Offset.FoldT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem Saturated.even (f : Saturated L K a i j) :
    ∃ n, lines L K j=2*n := by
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
  let p x := if axis x k=none ∧ allAt k q x ≠ 0 then 1 else 0
  have t (x) : (if axis x k=none then allAt k q x else 0) = 2*p x := by
    by_cases z : allAt k q x=0
    · simp [p,z]
    simp [p,test x z];split <;> decide
  have r := pin q k
  rw [funext t,census_mul,row] at r
  exact ⟨_,r.symm⟩

/-- The contact balance divisibility is ten, also with the degree-one correction. -/
theorem tenth (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (big : 3 ≤ subtotal K (emptyAt L))
    (tight : 12*subtotal K (occupied L) ≤
        10*subtotal K (emptyAt L)+6*subtotal K (single L)+4) :
    ∃ t, subtotal K (emptyAt L)=10*t := by
  obtain ⟨j,f,q⟩ := saturate h w s m big tight
  obtain ⟨t,e⟩ := f.even
  exact ⟨t,by omega⟩

end Ternary.Active.Refine.Foot.Offset.FoldT
