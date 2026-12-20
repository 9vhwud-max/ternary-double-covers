import Ternary.ContactGainLow
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem even_census (f : Window d → Nat) (h : ∀ x, f x % 2 = 0) :
    census 1 1 f % 2 = 0 := by
  induction d with
  | zero => exact h ()
  | succ n ih =>
    rw [census]
    apply ih
    intro x
    have := h (none,x); have := h (some 0,x); have := h (some 1,x); have := h (some 2,x)
    omega

private theorem parity (f : Window d → Nat) (i : Fin d) (h : ∀ x, allAt i f x % 2 = 0) :
    census 1 1 f % 2 = 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [census]
      apply even_census
      intro x
      simp only [Nat.one_mul]
      exact h (none,x)
    | succ j =>
      have row (u : Cut) : census 1 1 (fun x => f (u,x)) % 2 = 0 :=
        ih _ j (fun x => h (u,x))
      have := row none; have := row (some 0); have := row (some 1); have := row (some 2)
      rw [census]; simp only [Nat.one_mul,census_add]
      omega


private theorem arithmetic : ∀ a b c : Fin 5,
    let u := a.val+1
    let v := b.val+1
    let w := c.val+1
    u+v+w ≤ 11 → 60/u+60/v+60/w ≤ 52 →
    u+v+w=11 := by decide

private theorem top_sum (w : Five L) (p : pure L i x) (a : 8 ≤ actual L i x) :
    allAt i (crowd L) x = 12 := by
  have h := Refine.pressure x p.1.1 p.1.2.1
  have h0 : put x i none = x := by rw [←p.2.1,put_back]
  rw [allAt,sum4,sum3,h0,p.1.2.2.1,p.1.2.2.2.1] at h
  have u := Refine.weight w (keep p.1.1 (some 0))
  have v := Refine.weight w (keep p.1.1 (some 1))
  have z := Refine.weight w (keep p.1.1 (some 2))
  rw [actual,sum3,u.1,v.1,z.1] at a
  have t := arithmetic ⟨crowd L (put x i (some 0))-1,by omega⟩
    ⟨crowd L (put x i (some 1))-1,by omega⟩ ⟨crowd L (put x i (some 2))-1,by omega⟩
  simp only [Nat.sub_add_cancel u.2.1,Nat.sub_add_cancel v.2.1,Nat.sub_add_cancel z.2.1] at t

  have u' := t (by omega) (by omega)
  rw [allAt,sum4,sum3,h0,p.1.2.2.1]
  omega
private theorem twins (w : Five L) (p : pure L i x) (a : 8 ≤ actual L i x)
    (ij : i ≠ j) (eq : rank L i = rank L j) {b c f : Fin 3} (t : Triple b c f) :
    vote L (put x i (some b)) j + vote L (put x i (some c)) j +
    vote L (put x i (some f)) j = 2 := by
  have total := top_sum w p a
  have h0 : put x i none = x := by rw [←p.2.1,put_back]
  have pr := voice x p.1.1 p.1.2.1
  have full : allAt i (fun v => vote L v j) x = 4*vote L x j + 2*rival L i x j := by
    apply Nat.le_antisymm (pr j)
    apply Nat.le_of_not_lt; intro short
    have m (k) : allAt i (fun v => vote L v k) x + (if k=j then 1 else 0) ≤
        4*vote L x k + 2*rival L i x k := by
      by_cases e : k=j
      · subst k; simpa using Nat.succ_le_of_lt short
      simpa [e] using pr k
    have n := sumI_mono m
    rw [sumI_add,sumI_delta,sumI_add,sumI_mul,sumI_mul,p.1.2.2.2.1] at n
    change sumI _ + 1 ≤ 4*crowd L x + 2*4 at n
    rw [p.1.2.2.1] at n
    simp only [allAt,sum4,sum3,crowd,sumI_add] at n total
    omega
  have off : vote L x j = 0 := ite_eq_right (fun y => ij (p.2.2 j y.1.1).symm)
  obtain ⟨even,q⟩ := rivalry w p.1 ij (same_component eq)
  have on : rival L i x j = 1 := ite_eq_left ⟨(same_component eq).2,even,q⟩
  rw [allAt,reorder t,h0,off,on] at full
  omega


def Clean (L : List (Box d)) (K : Window d → Nat) :=
  ∀ x, K x ≠ 0 → count L x = 0 → spare L x < 10

private theorem exact_line (w : Five L) (p : pure L i (put x i none)) :
    allAt i (fun y => emptyAt L y * pay L i y) x =
      allAt i (fun y => occupied L y * pay L i y + pureBill L i y) x := by
  have b := pure_receipts w p
  have z := p.1.2.1
  have hp (u : Fin 3) : count L (put x i (some u)) = 2 := by
    simpa only [put_twice] using pos_of_pure p u
  have no (u : Fin 3) : ¬pure L i (put x i (some u)) := by
    intro s; have := s.1.2.1; rw [hp] at this; contradiction
  have f : pay L i (put x i none) = 60 := by rw [(Refine.weight w p.1.1).1,p.1.2.2.1]
  simp [allAt,sum4,sum3,occupied,emptyAt,z,hp,pureBill,p,no,f]
  simp only [sum3,put_twice] at b; omega

theorem pure_count (w : Five L) (s : Island L K a i)
    (small : Clean L K) :
    60 * subtotal K (emptyAt L) = 60 * subtotal K (occupied L) + subtotal K (spent L) := by
  let A (j : Fin d) (x) := K x * (emptyAt L x * pay L j x)
  let B (j : Fin d) (x) := K x * (occupied L x * pay L j x + pureBill L j x)
  have row (j : Fin d) (x) : allAt j (A j) x = allAt j (B j) x := by
    by_cases act : serves L j x ∧ K x ≠ 0
    · obtain ⟨g,n⟩ := act
      obtain ⟨u,z⟩ := g.2
      have p := (pure_of_small z (keep g u) (small _ (by rw [s.closed _ _ g]; exact n) z)).1
      have e : u=none := (axis_put_self x j u).symm.trans p.2.1
      subst u
      simpa only [A,B,allAt,sum4,sum3,s.closed x j g,Nat.mul_add] using
        congrArg (fun n => K x * n) (exact_line w p)
    have off (u) : A j (put x j u) = B j (put x j u) := by
      by_cases g : serves L j (put x j u)
      · have y : serves L j x := by simpa only [put_twice,put_back] using keep g (axis x j)
        have m : K x=0 := Classical.byContradiction fun e => act ⟨y,e⟩
        simp [A,B,s.closed x j y,m]
      simp [A,B,pay,vote,g,pureBill,show ¬pure L j (put x j u) from fun t => g t.1.1]
    simp only [allAt,sum4,sum3,off]
  have e (j) : census 1 1 (A j) = census 1 1 (B j) := by
    have m := congrArg (census 1 1) (funext (row j))
    rw [average,average] at m; omega
  have all := congrArg sumI (funext e)
  rw [←census_sumI 1 1 A,←census_sumI 1 1 B] at all
  have vis (x) (k : K x ≠ 0) : sumI (fun j => pay L j x) = 60 := by
    have y : ∃ j, serves L j x := by
      cases s.connected x k with
      | here => exact ⟨i,s.direction⟩
      | step _ h v => exact ⟨_,keep h v⟩
    simpa [reserve,y] using pooled w x
  have m (x) : sumI (fun j => A j x) = 60*(K x*emptyAt L x) := by
    by_cases k : K x = 0
    · simp [A,k,sumI_zero]
    simp only [A,sumI_mul,vis x k]; ac_rfl
  have n (x) : sumI (fun j => B j x) = 60*(K x*occupied L x) + K x*spent L x := by
    by_cases k : K x = 0
    · simp [B,k,sumI_zero]
    simp only [B,sumI_mul,sumI_add,vis x k,Nat.mul_add,spent]
    congr 1; ac_rfl
  rw [funext m,funext n,census_add,census_mul,census_mul] at all
  exact all


noncomputable def holeAt (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  K x * emptyAt L x * vote L x j

theorem clean_holes (h : Double L) (z : Clean L K) (x) :
    sumI (fun j => holeAt L K j x) = K x * emptyAt L x := by
  simp only [holeAt,sumI_mul]
  by_cases n : K x = 0
  · simp [n]
  by_cases g : count L x=0
  · obtain ⟨j,u⟩ := live_at h g
    have cap := (pure_of_small g u (z x n g)).1.1.2.2.1
    unfold crowd at cap; rw [cap,Nat.mul_one]
  simp [emptyAt,g]

theorem thin (h : Double L) (s : Island L K a i) (z : Clean L K)
    (lo : subtotal K (spare L) < 12) (j : Fin d) :
    ∃ k, j ≠ k ∧ rank L k = rank L i ∧
      ∀ x, K x ≠ 0 → count L x=0 → serves L k x → spare L x ≤ 2 := by
  let A (k) (x) := holeAt L K k x * spare L x
  have lim : sumI (fun k => census 1 1 (A k)) < 12 := by
    rw [←census_sumI 1 1 A]
    refine Nat.lt_of_le_of_lt (census_mono _ _ ?_) lo
    intro x
    simp only [A,Nat.mul_comm _ (spare L x),sumI_mul,clean_holes h z]
    by_cases e : count L x = 0 <;> simp [emptyAt,e,Nat.mul_comm]
  apply Classical.byContradiction; intro no
  have p (k) : 3*component L i k ≤ census 1 1 (A k) + 3*(if k=j then 1 else 0) := by
    by_cases ck : component L i k = 0
    · simp [ck]
    have low : component L i k = 1 := by unfold component at *; split <;> grind
    rw [low]
    by_cases kj : k=j
    · simp [kj]
    rw [ite_eq_right kj,Nat.mul_zero,Nat.add_zero]
    apply Nat.le_of_not_lt; intro small
    refine no ⟨k,Ne.symm kj,(rank_eq ck).symm,?_⟩
    intro y n g u
    have p := point_lower (A k) y
    rw [show A k y=spare L y by simp [A,holeAt,vote,u,emptyAt,g,show K y=1 by have := s.binary y; omega]] at p
    omega
  have t := sumI_mono p
  rw [sumI_mul,sumI_add,sumI_mul,sumI_delta] at t
  have pure := (pure_of_small s.hole s.direction (z _ (by rw [s.root]; decide) s.hole)).1
  have g := competitors _ s.direction
  rw [pure.1.2.2.2.1] at g; omega

private theorem transfer (s : Island L K a i) (z : Clean L K) (p : axis x j = none)
    (u : Cut) : holeAt L K j x = K (put x j u) * vote L (put x j u) j := by
  have iff : serves L j (put x j u) ↔ serves L j x :=
    ⟨fun q => by simpa only [put_twice,put_back] using keep q (axis x j),fun q => keep q u⟩
  by_cases v : serves L j x
  · by_cases n : K x = 0
    · simp [holeAt,s.closed x j v,n]
    obtain ⟨b,r⟩ := v.2
    have g := (pure_of_small r (keep v b) (z _ (by rw [s.closed x j v]; exact n) r)).1
    have e : b=axis x j := (axis_put_self _ _ _).symm.trans (g.2.1.trans p.symm)
    rw [e,put_back] at r
    simp [holeAt,s.closed x j v,emptyAt,r,vote,v,iff]
  simp [holeAt,vote,iff,v]

theorem even_dir (h : Double L) (w : Five L) (s : Island L K a i) (z : Clean L K)
    (lo : subtotal K (spare L) < 12) (j : Fin d) :
    census 1 1 (holeAt L K j) % 2 = 0 := by
  obtain ⟨k,jk,eq,cost⟩ := thin h s z lo j
  apply parity _ k
  intro x
  by_cases m : ∃ u, holeAt L K j (put x k u) ≠ 0
  · obtain ⟨u,c⟩ := m
    let y := put x k u
    have n : K y ≠ 0 := by intro t; simp [holeAt,show K (put x k u)=0 from t] at c
    have t : count L y = 0 := by
      apply Classical.byContradiction; intro b
      simp [holeAt,emptyAt,show count L (put x k u) ≠ 0 from b] at c
    have p : serves L j y := by
      apply Classical.byContradiction; intro b
      simp [holeAt,vote,show ¬serves L j (put x k u) from b] at c
    have e := (pure_of_small t p (z y n t)).1
    have ranks := ((fixed_outside s.direction (s.connected y n)).2 j p).trans eq.symm
    obtain ⟨_,v,g⟩ := rivalry w e.1 jk (same_component ranks)
    obtain ⟨r,a⟩ := g.2
    let b := put (put y j v) k r
    have nb : K b = 1 := by
      unfold b; rw [s.closed _ _ g,s.closed _ _ p]
      have := s.binary y; omega
    have q := keep g r
    obtain ⟨e',am⟩ := pure_of_small a q (z b (by omega) a)
    have low := cost b (by omega) a q
    have d : 8 ≤ actual L k b := by change actual L k b + spare L b = 10 at am; omega
    have tw := twins w e' d (Ne.symm jk) ranks.symm (b:=0) (c:=1) (f:=2)
      (by unfold Triple; decide)
    have star : vote L (put b k none) j = 0 := by
      have ax : axis b k=none := e'.2.1
      rw [←ax,put_back]
      exact ite_eq_right (fun h => jk (e'.2.2 j h.1.1))
    have id (v' : Cut) : holeAt L K j (put x k v') = vote L (put b k v') j := by
      have pe : axis (put x k v') j = none := by
        have m := e.2.1
        unfold y at m; rw [axis_put_other _ _ _ _ (Ne.symm jk)] at m ⊢; exact m
      rw [transfer s z pe v]
      have eb : put b k v' = put (put x k v') j v := by
        unfold b y; rw [put_twice,put_comm _ j k _ _ jk,put_twice]
      rw [←eb,s.closed b k q,nb,Nat.one_mul]
    change vote L (put b k (some 0)) j + vote L (put b k (some 1)) j +
      vote L (put b k (some 2)) j = 2 at tw
    simp only [allAt,sum4,sum3,id,tw,star]
  have off (u) : holeAt L K j (put x k u) = 0 := Classical.byContradiction fun b => m ⟨_,b⟩
  simp [allAt,sum4,sum3,off]

theorem clean_twenty (h : Double L) (w : Five L) (s : Island L K a i) (z : Clean L K) :
    20 ≤ subtotal K (spare L) := by
  have a := local_min h w s
  have e := pure_count w s z
  have v := balance L K
  by_cases high : 12 ≤ subtotal K (spare L)
  · omega
  have par {d : Nat} (f : Fin d → Nat) (p : ∀ j, f j % 2 = 0) : sumI f % 2=0 := by
    induction d with
    | zero => rfl
    | succ n ih =>
      have := ih (fun j => f j.succ) (fun j => p _)
      have := p 0
      rw [sumI]; omega
  have t := par _ (even_dir h w s z (by omega))
  rw [←census_sumI 1 1 (holeAt L K),funext (clean_holes h z)] at t
  change subtotal K (emptyAt L) % 2=0 at t
  omega

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
