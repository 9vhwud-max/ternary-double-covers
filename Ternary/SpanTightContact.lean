import Ternary.RingTightFinal
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

structure Profile (L : List (Box d)) (K : Window d → Nat)
    (a : Window d) (i j : Fin d) : Prop where
  h : Double L
  w : Five L
  s : Island L K a i
  m : subtotal K (multiple L) = 0
  b : subtotal K (lateHole L) = 0
  P : subtotal K (occupied L) = 192
  five : sumI (component L i) = 5
  cj : component L i j = 1
  cnt : lines L K j = 46
  there : ∀ k, k ≠ j → component L i k = 1 → ∀ x, K x ≠ 0 →
      serves L j x → Contact.hits L j k x = 2
  back : ∀ k, k ≠ j → component L i k = 1 → ∀ x, K x ≠ 0 →
      serves L k x → Contact.hits L k j x = 2

private theorem exact_hit (s : Island L K a i) (m : subtotal K (multiple L) = 0)
    (e : meet L K j k = 2*lines L K j) (ne : k ≠ j)
    (x) (n : K x ≠ 0) (g : serves L j x) : Contact.hits L j k x = 2 := by
  let f (y) := holeAt L K j y * (2-Contact.hits L j k y)
  have z (y) : f y + holeAt L K j y * Contact.hits L j k y = 2*holeAt L K j y := by
    by_cases p : K y=0
    · simp [f,holeAt,p]
    by_cases a : count L y=0
    · by_cases v : serves L j y
      · have t := voice _ v a k
        rw [show vote L y k=0 from ite_eq_right (fun u => ne (High.only s m p a u v))] at t
        change Contact.hits L j k y ≤ _ at t
        have : rival L j y k ≤ 1 := by unfold rival;split <;> decide
        unfold f; rw [←Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_comm]
      simp [f,holeAt,vote,v]
    simp [f,holeAt,emptyAt,a]
  have u := congrArg (census 1 1) (funext z)
  rw [census_add,census_mul] at u
  unfold meet subtotal lines at e
  have eq : census 1 1 f=0 := by omega
  obtain ⟨v,a⟩ := g.2
  have q := point_lower f (put x j v)
  have c := voice _ (keep g v) a k
  have p : K (put x j v) ≠ 0 := by rw [s.closed _ _ g];exact n
  rw [show vote L (put x j v) k=0 from ite_eq_right
    (fun u => ne (High.only s m p a u (keep g v)))] at c
  have : rival L j (put x j v) k ≤ 1 := by unfold rival;split <;> decide
  rw [eq] at q
  have hh : holeAt L K j (put x j v) = 1 := by
    simp [holeAt,emptyAt,a,vote,keep g,s.closed _ _ g,show K x=1 by have := s.binary x;omega]
  simp only [f,hh,Nat.one_mul,Contact.hits,allAt,put_twice] at q
  simp only [Contact.hits,allAt,put_twice] at c ⊢
  omega

theorem profile (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L)=0)
    (z : subtotal K (emptyAt L) = 230) (p : subtotal K (occupied L)=192) :
    ∃ j, Profile L K a i j := by
  obtain ⟨five,u,r,c⟩ := equal_axes h w s m (by omega) (by omega)
  rw [show u=46 by omega] at c
  have t := (RingTight.mass h w s m).2
  have row (j) : sumI (meet L K j) ≤ 552 * component L i j := by
    have v := sumI_mono (RingTight.cap s m j)
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,five,c] at v
    omega
  obtain ⟨j,cj,full⟩ : ∃ j, component L i j = 1 ∧ sumI (meet L K j) = 552 := by
    apply Classical.byContradiction; intro no
    have y (j) : sumI (meet L K j) ≤ 551 * component L i j := by
      have := row j
      have k : component L i j ≤ 1 := by unfold component;split <;> decide
      by_cases e : component L i j=1
      · have : sumI (meet L K j) ≠ 552 := fun r => no ⟨_,e,r⟩
        omega
      omega
    have a := sumI_mono y
    rw [sumI_mul,five] at a
    omega
  have cnt := c j
  rw [cj,Nat.mul_one] at cnt
  have hit (k) (ne : k ≠ j) (ck : component L i k=1) : meet L K j k = 92 := by
    have a := RingTight.cap s m j k
    rw [cnt,ck,ite_eq_right ne] at a
    apply Nat.le_antisymm (by omega)
    apply Nat.le_of_not_lt;intro bad
    have v (l) : meet L K j l + (if l=k then 1 else 0) ≤
        92 * component L i l + 92 * (if l=j then 1 else 0) := by
      by_cases e : l=k
      · subst l;rw [ck,ite_eq_left rfl];omega
      have y := RingTight.cap s m j l
      rw [cnt] at y
      rw [ite_eq_right e,Nat.add_zero]; exact y
    have a := sumI_mono v
    rw [sumI_add,sumI_delta,sumI_add,sumI_mul,sumI_mul,sumI_delta,five,full] at a
    omega
  refine ⟨j,h,w,s,m,b,p,five,cj,cnt,?_,?_⟩
  · intro k ne ck
    exact exact_hit s m (by rw [cnt,hit k ne ck]) ne
  intro k ne ck
  apply exact_hit s m _ (Ne.symm ne)
  rw [c,ck,←show meet L K j k = meet L K k j from opposite h s j k,hit k ne ck]

end Ternary.Active.Refine.Foot.Offset.SpanT
