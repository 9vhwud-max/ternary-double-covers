import Ternary.FoldTightStar
/-! Saturated rows of a symmetric contact matrix come in pairs of parallel lines. -/
namespace Ternary.Active.Refine.Foot.Offset.FoldT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem rigidity (C N : Fin d → Nat) (M : Fin d → Fin d → Nat) (Z : Nat)
    (cap : sumI C ≤ 5) (bit : ∀ j, C j ≤ 1)
    (off : ∀ j, C j = 0 → N j = 0)
    (symm : ∀ j k, M j k = M k j)
    (dom : ∀ j k, M j k ≤ 2*N j * C k + 2*N j * (if k=j then 1 else 0))
    (cnt : sumI N = Z) (cost : 12*Z ≤ sumI (fun j => sumI (M j)) + 4)
    (big : 3 ≤ Z) : sumI C=5 ∧ ∃ u, Z=5*u ∧ ∀ j, N j = u * C j := by
  let D (j k) := 2*N j * C k + 2*N j * (if k=j then 1 else 0) - M j k
  let R (j) := sumI (D j)
  have refund (j k) : D j k + M j k = 2*N j * C k + 2*N j * (if k=j then 1 else 0) :=
    Nat.sub_add_cancel (dom j k)
  have row (j) : R j + sumI (M j) = (2*sumI C+2)*N j := by
    have t := congrArg sumI (funext (refund j))
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_delta,Nat.mul_one,Nat.mul_right_comm] at t
    rw [Nat.add_mul]
    exact t
  have q := congrArg sumI (funext row)
  rw [sumI_add,sumI_mul,cnt] at q
  have five : sumI C = 5 := by
    apply Nat.le_antisymm cap
    apply Nat.le_of_not_lt; intro b
    have := Nat.mul_le_mul_right Z (show 2*sumI C+2 ≤ 10 by omega)
    omega
  rw [five] at q
  have limit : sumI R ≤ 4 := by omega
  have band (k) (v : C k=1) : 2*Z ≤ 10*N k + 4 ∧ 10*N k ≤ 2*Z + 4 := by
    have up (j) : 2*N j ≤ R j + 2*N k * C j := by
      by_cases e : k=j
      · subst j; rw [v,Nat.mul_one];omega
      have a := dom k j
      rw [ite_eq_right (Ne.symm e),Nat.mul_zero,Nat.add_zero,symm k j] at a
      have b := refund j k
      rw [v,Nat.mul_one] at b
      have : D j k ≤ R j := sumI_ge (D j) k
      omega
    have u := sumI_mono up
    rw [sumI_mul,cnt,sumI_add,sumI_mul,five] at u
    have dn (j) : M k j ≤ 2*N j + 2*N k * (if j=k then 1 else 0) := by
      by_cases e : j=k
      · subst j; simpa [v] using dom k k
      have a := dom j k
      rw [ite_eq_right (Ne.symm e),Nat.mul_zero,Nat.add_zero,symm j k,v,Nat.mul_one] at a
      omega
    have r := sumI_mono dn
    rw [sumI_add,sumI_mul,cnt,sumI_mul,sumI_delta] at r
    have b := row k
    rw [five] at b
    have := sumI_ge R k
    omega
  obtain ⟨k,v⟩ : ∃ k, C k=1 := by
    apply Classical.byContradiction; intro no
    have z (j) : C j=0 := by have := bit j;have : C j ≠ 1 := fun e => no ⟨j,e⟩; omega
    rw [funext z,sumI_zero] at five;contradiction
  have eq (j) : N j=N k * C j := by
    by_cases e : C j=0
    · simp [e,off j e]
    have y : C j=1 := by have := bit j;omega
    rw [y,Nat.mul_one]
    have := band j y;have := band k v;omega
  have t := congrArg sumI (funext eq)
  rw [sumI_mul,cnt,five] at t
  exact ⟨five,N k,by omega,eq⟩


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


structure Saturated (L : List (Box d)) (K : Window d → Nat)
    (a : Window d) (i j : Fin d) : Prop where
  h : Double L
  w : Five L
  s : Island L K a i
  m : subtotal K (multiple L) = 0
  five : sumI (component L i) = 5
  cj : component L i j = 1
  there : ∀ k, k ≠ j → component L i k = 1 → ∀ x, K x ≠ 0 →
      serves L j x → Contact.hits L j k x = 2
  back : ∀ k, k ≠ j → component L i k = 1 → ∀ x, K x ≠ 0 →
      serves L k x → Contact.hits L k j x = 2

theorem saturate (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (big : 3 ≤ subtotal K (emptyAt L))
    (tight : 12*subtotal K (occupied L) ≤
        10*subtotal K (emptyAt L)+6*subtotal K (single L)+4) :
    ∃ j, Saturated L K a i j ∧ subtotal K (emptyAt L)=5*lines L K j := by
  obtain ⟨ct,t⟩ := SpanT.adjusted h w s m
  have r : 12*subtotal K (emptyAt L) ≤ sumI (fun j => sumI (meet L K j)) + 4 := by omega
  have off (j) (e : component L i j=0) : lines L K j=0 := by
    have v (x) : holeAt L K j x=0 := by
      apply Classical.byContradiction;intro p
      obtain ⟨n,_,g⟩ := in_hole p
      have d := (fixed_outside s.direction (s.connected x n)).2 j g
      have : component L i j=1 := ite_eq_left (same_component d.symm)
      omega
    simp [lines,funext v,census_const]
  obtain ⟨five,u,z,c⟩ := rigidity (component L i) (lines L K) (meet L K) _ (w i)
    (fun k => by unfold component;split <;> decide) off (opposite h s) (RingTight.cap s m) ct r big
  have row (j) : sumI (meet L K j) ≤ 12*u * component L i j := by
    have v := sumI_mono (RingTight.cap s m j)
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,five,c] at v
    rw [Nat.mul_assoc 12 u (component L i j)]
    omega
  obtain ⟨j,cj,full⟩ : ∃ j, component L i j = 1 ∧ sumI (meet L K j) = 12*u := by
    apply Classical.byContradiction; intro no
    have y (j) : sumI (meet L K j) ≤ (12*u-1) * component L i j := by
      have := row j
      have c0 : component L i j = 0 ∨ component L i j = 1 := by unfold component;split <;> simp
      rcases c0 with e|e <;> rw [e] at this ⊢
      · omega
      have p : sumI (meet L K j) ≠ 12*u := fun r => no ⟨_,e,r⟩
      omega

    have a := sumI_mono y
    rw [sumI_mul,five] at a
    rw [show (12*u-1)*5=60*u-5 by omega] at a
    omega
  have cnt := c j
  rw [cj,Nat.mul_one] at cnt
  have hit (k) (ne : k ≠ j) (ck : component L i k=1) : meet L K j k = 2*u := by
    have a := RingTight.cap s m j k
    rw [cnt,ck,ite_eq_right ne] at a
    apply Nat.le_antisymm (by omega)
    apply Nat.le_of_not_lt;intro bad
    have v (l) : meet L K j l + (if l=k then 1 else 0) ≤
        2*u * component L i l + 2*u * (if l=j then 1 else 0) := by
      by_cases e : l=k
      · subst l;rw [ck,ite_eq_left rfl];omega
      have y := RingTight.cap s m j l
      rw [cnt] at y
      rw [ite_eq_right e,Nat.add_zero]; exact y
    have a := sumI_mono v
    rw [sumI_add,sumI_delta,sumI_add,sumI_mul,sumI_mul,sumI_delta,five,full] at a
    omega

  refine ⟨j,⟨h,w,s,m,five,cj,?_,?_⟩,by omega⟩
  · intro k ne ck
    exact exact_hit s m (by rw [cnt,hit k ne ck]) ne
  intro k ne ck
  apply exact_hit s m _ (Ne.symm ne)
  rw [c,ck,←show meet L K j k = meet L K k j from opposite h s j k,hit k ne ck,Nat.mul_one]

end Ternary.Active.Refine.Foot.Offset.FoldT
