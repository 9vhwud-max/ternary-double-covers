import Ternary.BeaconTightCost
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


private theorem rigidity (C N : Fin d → Nat) (M : Fin d → Fin d → Nat) (Z : Nat)
    (cap : sumI C ≤ 5) (bit : ∀ j, C j ≤ 1)
    (off : ∀ j, C j = 0 → N j = 0)
    (symm : ∀ j k, M j k = M k j)
    (dom : ∀ j k, M j k ≤ 2*N j * C k + 2*N j * (if k=j then 1 else 0))
    (cnt : sumI N = Z) (cost : 12*Z ≤ sumI (fun j => sumI (M j)) + 8)
    (big : Z=244 ∨ Z=238 ∨ Z=232 ∨ Z=226 ∨ Z=322) : ∃ j k, k ≠ j ∧ (N j=49 ∨ N j=45) ∧ M j k=2*N j ∧ M k j=2*N k := by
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
  have lim : sumI R ≤ 8 := by omega
  have band (k) (v : C k=1) : 10*N k ≤ 2*Z + R k := by
    have dn (j) : M k j ≤ 2*N j + 2*N k * (if j=k then 1 else 0) := by
      by_cases e : j=k
      · subst j;simpa [v] using dom k k
      have a := dom j k
      rw [ite_eq_right (Ne.symm e),Nat.mul_zero,Nat.add_zero,symm j k,v,Nat.mul_one] at a
      omega
    have r := sumI_mono dn
    rw [sumI_add,sumI_mul,cnt,sumI_mul,sumI_delta] at r
    have b := row k
    rw [five] at b;omega

  have ex (j) (v : C j=1) : 2*Z≤10*N j+8 := by
    have up (l) : 2*N l ≤ 2*N j*C l + R l := by
      by_cases e : j=l
      · subst l;rw [v,Nat.mul_one];omega
      have y := refund l j
      have p := dom j l
      rw [ite_eq_right (Ne.symm e),symm j l] at p
      rw [v,ite_eq_right e] at y
      have : D l j ≤ R l := sumI_ge _ _
      omega
    have := sumI_mono up
    rw [sumI_add,sumI_mul,cnt,sumI_mul,five] at this;omega
  have left : Z=244 ∨ Z=226 := by
    by_cases e : Z=238
    · have u (k) : 4*N k ≤ 188*C k + R k := by
        by_cases v : C k=1
        · have := band _ v;omega
        have z : C k=0 := by have := bit k;omega
        rw [off _ z];omega
      have t := sumI_mono u
      rw [sumI_mul,sumI_add,sumI_mul,cnt,five] at t;omega
    by_cases e : Z=232
    · have u (k) : 6*N k ≤ 276*C k + R k := by
        by_cases v : C k=1
        · have := band _ v;omega
        have z : C k=0 := by have := bit k;omega
        rw [off _ z];omega
      have t := sumI_mono u
      rw [sumI_mul,sumI_add,sumI_mul,cnt,five] at t;omega
    by_cases e : Z=322
    · have u (k) : 6*N k ≤ 384*C k + R k := by
        by_cases v : C k=1
        · have := band _ v;omega
        have z : C k=0 := by have := bit k;omega
        rw [off _ z];omega
      have t := sumI_mono u
      rw [sumI_mul,sumI_add,sumI_mul,cnt,five] at t;omega
    omega
  let T := if Z=244 then 49 else 45
  let A (k) := if N k=T then 1 else 0
  have b (k) (v : C k=1) : 10*N k≤2*Z+8 := by
    have := band _ v;have := sumI_ge R k;omega
  have cntA : sumI A = 4 := by
    by_cases p : Z=244
    · have z (k) : N k=48*C k+A k := by
        by_cases v : C k=1
        · have := ex k v;have := b k v;simp only [A,T,p,ite_true];split <;>omega
        have z : C k=0 := by have := bit k;omega
        simp [A,T,p,z,off _ z]
      have := congrArg sumI (funext z)
      rw [sumI_add,sumI_mul,cnt,five] at this;omega
    have z (k) : N k+A k=46*C k := by
      by_cases v : C k=1
      · have := ex k v;have := b k v;simp only [A,T,p,ite_false];split <;>omega
      have z : C k=0 := by have := bit k;omega
      simp [A,T,p,z,off _ z]
    have := congrArg sumI (funext z)
    rw [sumI_add,sumI_mul,cnt,five] at this;omega
  have pick (j) : ∃ k, k≠j ∧ N k=T := by
    apply Classical.byContradiction;intro no
    have q (k) : A k ≤ if k=j then 1 else 0 := by
      by_cases e : k=j
      · unfold A;rw [ite_eq_left e];split <;>omega
      simp [A,show N k≠T from fun r => no ⟨_,e,r⟩]
    have := sumI_mono q;rw [cntA,sumI_delta] at this;omega
  obtain ⟨j,_,u⟩ := pick ⟨0,by cases d with
    | zero => simp [sumI] at five
    | succ n => omega⟩
  obtain ⟨k,ne,v⟩ := pick j
  have tj : N j=49 ∨ N j=45 := by unfold T at u;split at u <;>omega
  have cj : C j=1 := by have := off j; have := bit j;omega
  have ck : C k=1 := by have := off k; have := bit k;omega

  have cost (l) : (if Z=244 then 2 else 8)*N l ≤
      (if Z=244 then 96 else 360)*C l + R l := by
    by_cases e : C l=1
    · have := band _ e;split <;>omega
    have z : C l=0 := by have := bit l;omega
    rw [off _ z,Nat.mul_zero];omega
  have tight : (if Z=244 then 96 else 360)*C j + R j ≤ (if Z=244 then 2 else 8)*N j := by
    apply Nat.le_of_not_lt; intro bad
    have v (l) : (if Z=244 then 2 else 8)*N l + (if l=j then 1 else 0) ≤
        (if Z=244 then 96 else 360)*C l + R l := by
      by_cases z : l=j
      · subst l;rw [ite_eq_left rfl];omega
      simpa [z] using cost l
    have := sumI_mono v
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_delta,cnt,five] at this
    split at this <;>omega
  suffices M j k=2*N j by exact ⟨j,k,ne,tj,this,by rw [symm,this,u,v]⟩
  by_cases e : Z=244
  · rw [ite_eq_left e,ite_eq_left e] at tight
    have t := dom k j
    rw [ite_eq_right (Ne.symm ne),symm k j,cj] at t
    apply Nat.le_antisymm (by omega);apply Nat.le_of_not_lt;intro bad
    have dn (l) : M j l + (if l=k then 1 else 0) ≤ 2*N l + 2*N j * (if l=j then 1 else 0) := by
      by_cases p : l=k
      · subst l;rw [ite_eq_left rfl];omega
      rw [ite_eq_right p,Nat.add_zero]
      by_cases h : l=j
      · subst l;simpa [cj] using dom j j
      have a := dom l j
      rw [ite_eq_right (Ne.symm h),Nat.mul_zero,Nat.add_zero,symm l j,cj,Nat.mul_one] at a
      omega
    have r := sumI_mono dn
    rw [sumI_add,sumI_add,sumI_mul,cnt,sumI_mul,sumI_delta,sumI_delta] at r
    have a := row j
    rw [five] at a
    simp only [T,e,ite_true] at u
    omega
  rw [ite_eq_right e,ite_eq_right e] at tight
  have := sumI_ge (D j) k
  change D j k ≤ R j at this
  have a := refund j k;rw [ck,ite_eq_right ne] at a
  simp only [T,ite_eq_right e] at u
  omega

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



private theorem paired (h : Double L) (s : Island L K a i) (ne : k≠j)
    (there : ∀ x, K x ≠ 0 → serves L j x → Contact.hits L j k x = 2)
    (back : ∀ x, K x ≠ 0 → serves L k x → Contact.hits L k j x = 2) :
    ∃ n, lines L K j=2*n := by
  let g (x) := K x * vote L x j
  let q (x) := if axis x j=none then g x else 0
  have row : census 1 1 q = lines L K j := by
    have r := returns h s j j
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
        · simp [g,s.closed x j b,vote,b,keep b]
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
    obtain ⟨u,z⟩ := SpanT.cross (there y n b)
    have ny : K (put y j u) ≠ 0 := by rw [s.closed _ _ b];exact n
    have hits := back _ ny z
    have part (a) : vote L (put (put y j u) k a) j = q (put y k a) := by
      have nx : K (put (put y j u) k a) ≠ 0 := by rw [s.closed _ _ z];exact ny
      rw [put_comm _ _ _ _ _ (Ne.symm ne)] at nx ⊢
      by_cases b' : serves L j (put y k a)
      · rw [s.closed _ _ b'] at nx
        simp [q,g,vote,b',keep b',axis_put_other _ _ _ _ ne,p,
          show K (put y k a)=1 by have := s.binary (put y k a);omega]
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


theorem residues (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0)
    (tight : 12*subtotal K (occupied L) ≤
        10*subtotal K (emptyAt L)+6*subtotal K (single L)+8) :
    let Z := subtotal K (emptyAt L); ¬(Z=244 ∨ Z=238 ∨ Z=232 ∨ Z=226 ∨ Z=322) := by
  intro Z big
  obtain ⟨ct,t⟩ := SpanT.adjusted h w s m
  have r : 12*subtotal K (emptyAt L) ≤ sumI (fun j => sumI (meet L K j)) + 8 := by omega
  have off (j) (e : component L i j=0) : lines L K j=0 := by
    have v (x) : holeAt L K j x=0 := by
      apply Classical.byContradiction;intro p
      obtain ⟨n,_,g⟩ := in_hole p
      have d := (fixed_outside s.direction (s.connected x n)).2 j g
      have : component L i j=1 := ite_eq_left (same_component d.symm)
      omega
    simp [lines,funext v,census_const]
  obtain ⟨j,k,ne,z,b,c⟩ := rigidity (component L i) (lines L K) (meet L K) _ (w i)
    (fun k => by unfold component;split <;> decide) off (opposite h s) (RingTight.cap s m) ct r big
  obtain ⟨r,u⟩ := paired h s ne (exact_hit s m b ne) (exact_hit s m c (Ne.symm ne))
  omega



end Ternary.Active.Refine.Foot.Offset.BeaconT
