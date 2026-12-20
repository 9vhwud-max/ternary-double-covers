import Ternary.StreamRoute

/-! A budget may vary from one marked window to the next. Every unit
of this budget is available just once, even to several later ranks. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {r n : Nat}

def Budget (L : List (Box d)) (B : Window d → Nat) :=
  ∀ r x, 3 * pressure L r x ≤ quota L r x * B x

variable {K B : Window d → Nat}

theorem outgoing (cov : Double L) (m : ∀ x, K x ≤ 1) (r : Nat) (x : Window d) :
    toward L K r x ≤ pressure L r x := by
  apply sumI_mono
  intro i
  by_cases p : Uses L r i x
  · have e : allAt i (fun y => K y * emptyAt L y) x ≤ 1 := by
      apply Nat.le_trans _ (odd_unique cov i x p.2.1)
      apply Cascade.Adapt.all_le
      intro y
      simpa using Nat.mul_le_mul_right (emptyAt L y) (m y)
    simpa using Nat.mul_le_mul_left (bill L r i x) e
  simp [bill,p]

theorem shrink (cov : Double L) (m : ∀ x, K x ≤ 1) (b : Budget L B)
    (x : Window d) (n : Nat) :
    3 * sent L K (n+1) x + left L (n+1) x * B x ≤
      3 * (3 * sent L K n x + left L n x * B x) := by
  have bound := Nat.le_trans (Nat.mul_le_mul_left 3 (outgoing cov m n x)) (b n x)
  have a := Nat.mul_le_mul_left (left L n x) bound
  have id : left L n x * (quota L n x * B x) + left L (n+1) x * B x =
      3 * (left L n x * B x) := by
    rw [left]
    calc
      _ = (left L n x * B x) * quota L n x +
        (left L n x * B x) * (3 - quota L n x) := by ac_rfl
      _ = _ := by rw [←Nat.mul_add,Nat.add_sub_of_le (quota_le L n x),Nat.mul_comm]
  rw [sent,Nat.mul_add,Nat.mul_left_comm 3 (left L n x)]
  omega

theorem reserved (cov : Double L) (m : ∀ x, K x ≤ 1) (b : Budget L B)
    (x : Window d) (n : Nat) :
    3 * sent L K n x + left L n x * B x ≤ 3^n * B x := by
  induction n with
  | zero => simp [sent,left]
  | succ n ih =>
    refine Nat.le_trans (shrink cov m b x n) ?_
    rw [Nat.pow_succ,Nat.mul_right_comm _ _ (B x),Nat.mul_comm _ 3]
    exact Nat.mul_le_mul_left 3 ih

theorem across (cov : Double L) (m : ∀ x, K x ≤ 1) (b : Budget L B) :
    6 * subtotal K (emptyAt L) ≤ census 1 1 B := by
  have row (x) : 3 * sent L K (endRank L) x ≤ 3^(endRank L) * B x :=
    Nat.le_trans (Nat.le_add_right _ _) (reserved cov m b x _)
  have h := census_mono 1 1 row
  rw [census_mul,census_mul] at h
  have z := invoice cov K
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<3 by decide) (n:=endRank L))
  rw [show 3^(endRank L) * (6 * subtotal K (emptyAt L)) =
    3 * (2 * 3^(endRank L) * subtotal K (emptyAt L)) by rw [show 6=3*2 by decide]; ac_rfl]
  omega

/-- The same weight cannot pay a different set of holes a second time. -/
theorem disjoint_payment (cov : Double L) {J : Window d → Nat}
    (m : ∀ x, K x + J x ≤ 1) (b : Budget L B) (x : Window d) (n : Nat) :
    3 * (sent L K n x + sent L J n x) + left L n x * B x ≤ 3^n * B x := by
  have e (r) : toward L (fun y => K y + J y) r x = toward L K r x + toward L J r x := by
    unfold toward
    rw [←sumI_add]; apply congrArg sumI; funext i
    simp only [allAt,sum4,sum3,Nat.add_mul,Nat.mul_add]
    ac_rfl
  have p : sent L (fun y => K y + J y) n x = sent L K n x + sent L J n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sent,sent,sent,e,ih,Nat.mul_add,Nat.mul_add]; ac_rfl
  rw [←p]
  exact reserved cov m b x n

theorem global (cov : Double L) (b : Budget L B) :
    6 * holes L ≤ census 1 1 B := by
  simpa only [subtotal,Nat.one_mul,holes] using
    across cov (K:=fun _ => 1) (fun _ => Nat.le_refl _) b

def allowance (L : List (Box d)) (x : Window d) := 6 * (count L x - 1)

theorem allowance_total (L : List (Box d)) :
    census 1 1 (allowance L) + 6 * 4^d =
      6 * (2^d * L.length) + 6 * holes L := by
  have q (x) : allowance L x + 6 = 6 * count L x + 6 * emptyAt L x := by
    unfold allowance emptyAt; split <;> omega
  have b := congrArg (census 1 1) (funext q)
  rw [census_add,census_add,census_const,census_mul,census_mul,census_count] at b
  unfold holes
  exact b

/-- Any excess not funded locally is compared with all unused allowances,
not just those on the component's own island. -/
theorem compensate (cov : Double L) (b : Budget L B)
    (pool : census 1 1 B ≤ census 1 1 (allowance L)) : 2^d ≤ L.length := by
  have := allowance_total L
  have := global cov b
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]; omega

theorem small_support (cov : Double L)
    (p : ∀ r x, pressure L r x ≤ 6 * (count L x - 1)) : 2^d ≤ L.length := by
  refine compensate (B:=allowance L) cov ?_ (Nat.le_refl _)
  intro r x
  by_cases q : quota L r x = 3
  · rw [q]; exact Nat.mul_le_mul_left _ (p r x)
  have e : quota L r x = pop L r x := by
    have z : ¬ Star L r x := fun h => q (ite_eq_left h)
    rw [quota,ite_eq_right z] at q ⊢
    omega
  rw [e]
  have h : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  have u : 3 * count L x ≤ allowance L x := by unfold allowance; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (pressure_cap L r x))
  rw [←Nat.mul_assoc,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ u

end Ternary.Active.Refine.Stream
