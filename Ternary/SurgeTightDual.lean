import Ternary.SurgeTightFinal
namespace Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


private theorem adjusted (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) :
    sumI (lines L K) = subtotal K (emptyAt L) ∧
    22*subtotal K (emptyAt L) + 6*subtotal K (single L) + 2*subtotal K (hot L) ≤ 12*subtotal K (occupied L) +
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
  have test (x) : 7*(K x * occupied L x * crowd L x) + A x + 6*(K x * single L x) + 2*(K x * hot L x) ≤
      12*(K x * occupied L x) + K x * crowd L x * crowd L x := by
    by_cases n : K x=0
    · simp [n,A]
    have e := one x
    rw [show K x=1 by have := s.binary x;omega] at e ⊢
    by_cases z : count L x = 0
    · simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega] at e
      simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega,occupied,e,single,hot]
    simp [A,emptyAt,z,occupied,single,hot]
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
  change 22*census 1 1 A + 6*subtotal K (single L) + 2*subtotal K (hot L) ≤ 12*subtotal K (occupied L) +
    census 1 1 (fun x => K x * crowd L x * crowd L x)
  unfold subtotal; omega


private theorem rigidity (C N : Fin d → Nat) (M : Fin d → Fin d → Nat) (Z : Nat)
    (cap : sumI C ≤ 5) (bit : ∀ j, C j ≤ 1)
    (off : ∀ j, C j = 0 → N j = 0)
    (symm : ∀ j k, M j k = M k j)
    (dom : ∀ j k, M j k ≤ 2*N j * C k + 2*N j * (if k=j then 1 else 0))
    (cnt : sumI N = Z) (H : Nat) (cost : 12*Z+2*H ≤ sumI (fun j => sumI (M j)) + 4)
    (diag : ∀ j, M j j=4*N j)
    (big : 3 ≤ Z) : ∀ j, C j=1 → 12*N j + H ≤ sumI (M j) + 2 ∧
      10*N j ≤ 2*Z+4 ∧ 2*Z ≤ 10*N j+4 ∧
      (∀ k, C k=1 → k≠j →
        12*N j + H = sumI (M j) + 2 →
        12*N k + H = sumI (M k) + 2 →
        M j k = 2*N j → 2≤H) := by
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
  intro j cj
  have sym (k) : D j k = D k j := by
    by_cases e : k=j
    · subst k;rfl
    have a0 := refund j k
    have b0 := refund k j
    rw [ite_eq_right e] at a0
    rw [ite_eq_right (Ne.symm e),symm k j] at b0
    by_cases z : C k=0
    · rw [z] at a0;rw [off k z] at b0;omega
    by_cases y : C j=0
    · rw [y] at b0;rw [off j y] at a0;omega
    have c : C j=1 := by have := bit j;omega
    have d : C k=1 := by have := bit k;omega
    have := band j c;have := band k d
    rw [d] at a0;rw [c] at b0;omega
  have none : D j j=0 := by
    have b := refund j j
    rw [diag j,ite_eq_left rfl] at b
    by_cases e : C j=0
    · rw [off j e] at b;omega
    rw [show C j=1 by have := bit j;omega] at b;omega
  have test (k) : D j k + R j * (if k=j then 1 else 0) ≤ R k := by
    by_cases e : k=j
    · subst k;simp [none]
    rw [ite_eq_right e,Nat.mul_zero,Nat.add_zero,sym k]
    exact sumI_ge _ _
  have t := sumI_mono test
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at t
  change R j + R j ≤ _ at t
  have y := row j
  rw [five] at y
  have := band j cj
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k ck ne aj ak mk
  have v := row k;rw [five] at v
  have no : D j k=0 := by
    have b := refund j k
    rw [mk,ck,ite_eq_right ne] at b;omega
  have cap (l) : D j l + R j * (if l=j then 1 else 0) + R k * (if l=k then 1 else 0) ≤ R l := by
    by_cases e : l=k
    · subst l;rw [no,ite_eq_right ne,ite_eq_left rfl];omega
    rw [ite_eq_right e,Nat.mul_zero,Nat.add_zero];exact test l
  have u := sumI_mono cap
  rw [sumI_add,sumI_add,sumI_mul,sumI_delta,sumI_mul,sumI_delta] at u
  change R j + R j * 1 + R k * 1 ≤ _ at u
  omega

theorem margin (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0)
    (big : 3 ≤ subtotal K (emptyAt L))
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+6*subtotal K (single L)+4) (j) (cj : component L i j=1) :
    12*lines L K j + subtotal K (hot L) ≤ sumI (meet L K j)+2 ∧
      10*lines L K j ≤ 2*subtotal K (emptyAt L)+4 ∧ 2*subtotal K (emptyAt L) ≤ 10*lines L K j+4 ∧
      (∀ k, component L i k=1 → k≠j →
        12*lines L K j + subtotal K (hot L) = sumI (meet L K j) + 2 →
        12*lines L K k + subtotal K (hot L) = sumI (meet L K k) + 2 →
        meet L K j k = 2*lines L K j → 2≤subtotal K (hot L)) := by
  obtain ⟨t,v⟩ := adjusted h w s m
  refine rigidity (component L i) (lines L K) (meet L K) _ (w i) ?_ ?_ (opposite h s)
    (RingTight.cap s m) t _ (by omega) ?_ big j cj
  · intro j;unfold component;split <;> decide
  · intro j z
    have e (x) : holeAt L K j x = 0 := by
      by_cases n : K x=0
      · simp [holeAt,n]
      have p : ¬serves L j x := by
        intro g
        have r := (fixed_outside s.direction (s.connected x n)).2 j g
        have : component L i j=1 := ite_eq_left (same_component r.symm)
        omega
      simp [holeAt,vote,p]
    simp [lines,funext e,census_const]
  intro k
  have diag (x) : holeAt L K k x * Contact.hits L k k x = 4 * holeAt L K k x := by
    by_cases t : serves L k x
    · rw [show Contact.hits L k k x=4 by simp [Contact.hits,allAt,sum4,sum3,vote,keep t]]
      omega
    simp [holeAt,vote,t]
  rw [meet,subtotal,funext diag,census_mul];rfl

end Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
