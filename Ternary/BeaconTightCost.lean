import Ternary.BeaconTightHit
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000

open SurgeT

theorem burden (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) :
    sumI (lines L K) = subtotal K (emptyAt L) ∧
    22*subtotal K (emptyAt L) + 6*subtotal K (single L) + 2*subtotal K (SurgeT.hot L) ≤ 12*subtotal K (occupied L) +
      sumI (fun j => sumI (meet L K j)) := by
  let A (x) := K x * emptyAt L x
  have one (x) : K x * emptyAt L x * crowd L x = A x := by
    by_cases n : K x = 0
    · simp [n,A]
    by_cases z : count L x=0
    · obtain ⟨j,g⟩ := live_at h z
      have t := (crowd_size w g).1
      have p := point_lower (fun x => K x * multiple L x) x
      change _ ≤ subtotal K (multiple L) at p
      rw [m,show K x = 1 by have := s.binary x; omega,Nat.one_mul] at p
      simp [multiple,z] at p
      rw [show crowd L x = 1 by omega,Nat.mul_one]
    simp [A,emptyAt,z]
  have flow : census 1 1 (fun x => K x * occupied L x * crowd L x) =
      3*census 1 1 (fun x => K x * emptyAt L x * crowd L x) := by
    have row (x) (j) : allAt j K x * vote L x j = 4*K x * vote L x j := by
      by_cases p : serves L j x
      · simp only [allAt,sum4,sum3,s.closed x j p]
        rw [show K x + (K x + K x + K x) = 4*K x by omega]
      simp [vote,p]
    have eq : contactsAt L K = fun x => 4 * (K x * emptyAt L x * crowd L x) := by
      funext x; simp only [contactsAt,row,sumI_mul,crowd]; ac_rfl
    have y := collect h K
    rw [eq,census_mul] at y
    have g (x) : K x * crowd L x =
        K x * occupied L x * crowd L x + K x * emptyAt L x * crowd L x := by
      unfold occupied emptyAt; split <;> simp
    rw [funext g,census_add] at y; omega
  rw [funext one] at flow

  constructor
  · unfold lines
    rw [←census_sumI 1 1 (holeAt L K)]
    simp only [holeAt,sumI_mul]
    change census 1 1 (fun x => K x * emptyAt L x * crowd L x) = _
    rw [funext one];rfl
  have mt (j) : sumI (meet L K j) =
      census 1 1 (fun x => K x * vote L x j * crowd L x) := by
    change sumI (fun k => meet L K j k) = _
    simp only [meet,returns h s,crowd,←sumI_mul]
    exact (census_sumI 1 1 (fun k x => K x * vote L x j * vote L x k)).symm
  have test (x) : 7*(K x * occupied L x * crowd L x) + A x + 6*(K x * single L x) + 2*(K x * SurgeT.hot L x) ≤
      12*(K x * occupied L x) + K x * crowd L x * crowd L x := by
    by_cases n : K x=0
    · simp [n,A]
    have e := one x
    rw [show K x=1 by have := s.binary x;omega] at e ⊢
    by_cases z : count L x = 0
    · simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega] at e
      simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega,occupied,e,single,SurgeT.hot]
    simp [A,emptyAt,z,occupied,single,SurgeT.hot]
    have := Refine.debit 3 (crowd L x)
    by_cases hi : crowd L x=5
    · simp [hi]
    rw [ite_eq_right hi]
    split
    · rcases (show crowd L x=0 ∨ crowd L x=1 by omega) with e|e <;> rw [e] <;> decide
    omega
  have u := census_mono 1 1 test
  rw [census_add,census_add,census_add,census_add,census_mul,flow,census_mul,census_mul,census_mul] at u
  rw [funext mt,←census_sumI 1 1 (fun j x => K x * vote L x j * crowd L x)]
  simp only [Nat.mul_right_comm (K _) (vote L _ _),sumI_mul]
  change 22*census 1 1 A + 6*subtotal K (single L) + 2*subtotal K (SurgeT.hot L) ≤ 12*subtotal K (occupied L) +
    census 1 1 (fun x => K x * crowd L x * crowd L x)
  unfold subtotal; omega



private theorem rigidity (C N : Fin d → Nat) (M : Fin d → Fin d → Nat) (Z : Nat)
    (cap : sumI C ≤ 5) (bit : ∀ j, C j ≤ 1)
    (off : ∀ j, C j = 0 → N j = 0)
    (symm : ∀ j k, M j k = M k j)
    (dom : ∀ j k, M j k ≤ 2*N j * C k + 2*N j * (if k=j then 1 else 0))
    (cnt : sumI N = Z) (H : Nat) (cost : 12*Z+2*H ≤ sumI (fun j => sumI (M j)) + 8)
    (r : Nat) (big : Z=5*(2*r)) (lo : 1≤r) (B : Fin d → Nat) (avoid : 12*Z+2*H+2*sumI B ≤ sumI (fun j => sumI (M j)) + 8)
    (gap : ∀ {j k}, k≠j → N j=2*r → N k=2*r → M j k+1≠4*r)
    (diag : ∀ j, M j j=4*N j) :
    sumI C=5 ∧ ∃ j, C j=1 ∧ B j=0 ∧ N j=2*r ∧
      (∀ k, k≠j → C k=1 → M j k=2*N j ∧ M k j=2*N k) ∧
      ∃ A : Fin d → Fin d → Nat,
      H + sumI (fun j => sumI (A j)) ≤ 4 ∧
      ∀ k l, k≠l → C k=1 → C l=1 → A k l=0 → M k l=2*N k := by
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

  have bound (k) : N k≤2*r*C k := by
    by_cases z : C k=0
    · rw [off _ z,z,Nat.mul_zero];omega
    have c : C k=1 := by have := bit k;omega
    rw [c,Nat.mul_one];have := band k c; have := sumI_ge R k;omega
  have eq (k) : N k = 2*r*C k := by
    have := bound k
    apply Nat.le_antisymm this
    apply Nat.le_of_not_lt;intro bad
    have v (l) : N l + (if l=k then 1 else 0) ≤ 2*r*C l := by
      by_cases e : l=k
      · subst l;rw [ite_eq_left rfl];omega
      simp [e,bound l]
    have r := sumI_mono v
    rw [sumI_add,sumI_delta,sumI_mul,cnt,five] at r;omega
  let A j k := if D j k=0 then 0 else 1
  have cost' (j k) : 2*A j k ≤ D j k := by
    by_cases cj : C j=0
    · have := refund j k; rw [off j cj] at this
      have : D j k=0 := by omega
      simp [A,this]
    have nj : N j=2*r := by rw [eq j,show C j=1 by have := bit j;omega,Nat.mul_one]
    by_cases e : k=j
    · subst k
      have r := refund j j; rw [diag,ite_eq_left rfl,show C j=1 by have := bit j;omega] at r
      have : D j j=0 := by have := bit j;omega
      simp [A,this]
    have row0 := refund j k; rw [ite_eq_right e] at row0
    by_cases ck : C k=0
    · rw [ck] at row0
      have : D j k=0 := by omega
      simp [A,this]
    have nk : N k=2*r := by rw [eq k,show C k=1 by have := bit k;omega,Nat.mul_one]
    have := gap e nj nk
    rw [show C k=1 by have := bit k;omega,Nat.mul_one] at row0
    have := bit k
    unfold A;split <;>omega
  have z (j) : 2*sumI (A j) ≤ R j := by
    have := sumI_mono (cost' j); rw [sumI_mul] at this;exact this
  have v := sumI_mono z;rw [sumI_mul] at v
  obtain ⟨j,cj,free,zj⟩ : ∃ j, C j=1 ∧ B j=0 ∧ sumI (A j)=0 := by
    apply Classical.byContradiction;intro no
    have u (j) : C j ≤ B j + sumI (A j) := by
      have := bit j
      apply Nat.le_of_not_lt;intro e
      exact no ⟨j,by omega,by omega,by omega⟩
    have t := sumI_mono u
    rw [five,sumI_add] at t;omega
  have good' (k l) (e : k≠l) (_ : C k=1) (cl : C l=1) (z : A k l=0) : M k l=2*N k := by
    have r := refund k l;rw [cl,ite_eq_right (Ne.symm e)] at r
    unfold A at z; split at z <;>omega
  refine ⟨five,j,cj,free,by rw [eq,cj,Nat.mul_one],?_,A,by omega,good'⟩
  intro k e ck
  have p := good' j k (Ne.symm e) cj ck (by have := sumI_ge (A j) k;omega)
  exact ⟨p,by rw [symm,p,eq j,eq k,cj,ck]⟩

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




theorem budget (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (B : Fin d → Nat)
    (tight : 12*subtotal K (occupied L)+2*sumI B ≤
        10*subtotal K (emptyAt L)+6*subtotal K (single L)+8)
    (p : Nat) (big : subtotal K (emptyAt L) = 5*(2*p)) (lo : 1≤p) :
    ∃ j, FoldT.Saturated L K a i j ∧ B j=0 ∧ lines L K j=2*p ∧ ∃ A : Fin d → Fin d → Nat,
      subtotal K (SurgeT.hot L) + sumI (fun j => sumI (A j)) ≤ 4 ∧
      ∀ k l, k≠l → dims L i j k=1 → dims L i j l=1 → A k l=0 → good L K k l := by
  obtain ⟨ct,t⟩ := burden h w s m
  have r : 12*subtotal K (emptyAt L) + 2*subtotal K (SurgeT.hot L) ≤
      sumI (fun j => sumI (meet L K j)) + 8 := by omega
  have off (j) (e : component L i j=0) : lines L K j=0 := by
    have v (x) : holeAt L K j x=0 := by
      apply Classical.byContradiction;intro p
      obtain ⟨n,_,g⟩ := in_hole p
      have d := (fixed_outside s.direction (s.connected x n)).2 j g
      have : component L i j=1 := ite_eq_left (same_component d.symm)
      omega
    simp [lines,funext v,census_const]

  have diag (j) : meet L K j j=4*lines L K j := by
    have p (x) : holeAt L K j x * Contact.hits L j j x = 4 * holeAt L K j x := by
      by_cases t : serves L j x
      · rw [show Contact.hits L j j x=4 by simp [Contact.hits,allAt,sum4,sum3,vote,keep t]]
        omega
      simp [holeAt,vote,t]
    rw [meet,subtotal,funext p,census_mul];rfl
  obtain ⟨five,j,cj,free,c,g,A,cost,ok⟩ := rigidity (component L i) (lines L K) (meet L K) _ (w i)
    (fun k => by unfold component;split <;> decide) off (opposite h s) (RingTight.cap s m) ct _ r p big lo B (by omega)
    (fun e => planegap h s m e) diag
  have sat : FoldT.Saturated L K a i j := ⟨h,w,s,m,five,cj,
    fun k ne ck => exact_hit s m (g k ne ck).1 ne,
    fun k ne ck => exact_hit s m (g k ne ck).2 (Ne.symm ne)⟩
  refine ⟨j,sat,free,c,A,cost,?_⟩
  intro k l e ek el a
  exact exact_hit s m (ok k l e (other ek).2 (other el).2 a) (Ne.symm e)

end Ternary.Active.Refine.Foot.Offset.BeaconT
