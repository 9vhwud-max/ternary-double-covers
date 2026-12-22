import Ternary.DawnMix

/-! Repeat a mixed instance rather than attacking it with a single
very accurate seed. The rational prices below are cleared of denominators. -/
namespace Ternary.EmberLift
open DawnMix Lift
set_option maxHeartbeats 1800000

variable {d r : Nat} {S M : List (Box d)}

theorem pad {b : Nat} (z : Realized r b) (u : Nat) :
    Realized (r+u) (2^u*b) := by
  obtain ⟨B,g,l⟩ := z
  refine ⟨tensor (partition u) B,fun t => ?_,?_⟩
  · rw [count_tensor,(partition_spec _).2,g]
  · rw [len_tensor,(partition_spec _).1,l]

/-- The exact affine iteration without natural-number subtraction. -/
theorem iterate {b a : Nat} (h : Mixed S M) (z : Realized r b)
    (q : a + M.length = 2^d) (t : Nat) :
    ∃ n, Realized (r+d*t) n ∧
      a*n + S.length*2^r*M.length^t =
      S.length*2^(r+d*t) + a*b*M.length^t := by
  induction t with
  | zero => refine ⟨b,by simpa using z,by simp;omega⟩
  | succ i ih =>
    obtain ⟨n,⟨B,w,l⟩,e⟩ := ih
    obtain ⟨u,v⟩ := lifted h w
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine ⟨_,⟨_,u,rfl⟩,?_⟩
    rw [v,l,Nat.pow_add 2 (r+d*i) d,Nat.pow_succ M.length i]
    have := congrArg (M.length * ·) e
    have := congrArg (S.length * 2^(r+d*i) * ·) q
    grind

/-- Price p/q is lost by at least k numerator units. -/
def Loss (p q k : Nat) (S M : List (Box d)) :=
  q*S.length + p*M.length + k ≤ p*2^d

private theorem prevent {s m v p q a k t b z : Nat}
    (e : q*s + p*m + k ≤ p*a) (km : 0 < k)
    (vpos : 0 < v)
    (hyp : p*(a*v) ≤ q*z)
    (back : m*(p*(a*v)) + t*k*(a*v) ≤ m*(q*z))
    (eqn : z = s*v + m*b) :
    m*(p*v) + (t+1)*k*v ≤ m*(q*b) := by
  have z1 := Nat.mul_le_mul_right v e
  have zm : 0 < m := by
    have nz := Nat.mul_pos km vpos
    apply Nat.pos_of_ne_zero
    intro m0
    rw [m0,Nat.zero_mul,Nat.add_zero] at eqn
    rw [m0,Nat.mul_zero,Nat.add_zero,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at z1
    rw [eqn] at hyp
    omega
  have a0 : m ≤ a := by
    have hp : 0 < p := by
      apply Nat.pos_of_ne_zero; intro u;rw [u] at e;omega
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have z2 := Nat.mul_le_mul_left m z1
  have z3 := Nat.mul_le_mul_left (t*k*v) a0
  apply Nat.le_of_mul_le_mul_left _ zm
  apply Nat.le_of_add_le_add_left (a:=m*q*s*v)
  calc
    _ = m*((q*s+p*m+k)*v) + (t*k*v)*m := by grind
    _ ≤ m*(p*a*v) + (t*k*v)*a := Nat.add_le_add z2 z3
    _ = m*(p*(a*v)) + t*k*(a*v) := by ac_rfl
    _ ≤ m*(q*z) := back
    _ = _ := by rw [eqn];grind

/-- If there are no full violations through the given horizon,
the initial seed must have enough excess to survive all steps. -/
theorem drift {p q k t b : Nat} (h : Mixed S M) (loss : Loss p q k S M)
    (kp : 0 < k) (z : Realized r b)
    (lo : ∀ j, j ≤ r+d*t → ∀ y, Realized j y → p*2^j ≤ q*y) :
    M.length*(p*2^r) + t*k*2^r ≤ M.length*(q*b) := by
  induction t generalizing r b with
  | zero =>
    simpa using Nat.mul_le_mul_left M.length (lo r (by simp) b z)
  | succ t ih =>
    obtain ⟨B,w,l⟩ := z
    obtain ⟨u,v⟩ := lifted h w
    rw [l] at v
    have y : Realized (r+d) (lift S M B).length := ⟨_,u,rfl⟩
    have f : r+d+d*t = r+d*(t+1) := by rw [Nat.mul_succ];omega
    have z0 := lo (r+d) (by omega) _ y
    have z1 := ih y (fun j a => lo j (by omega))
    rw [Nat.pow_add,Nat.mul_comm (2^r)] at z0 z1
    exact prevent loss kp (Nat.two_pow_pos r) z0 z1 v

theorem below {p q k t b : Nat} (h : Mixed S M) (loss : Loss p q k S M)
    (kp : 0 < k) (z : Realized r b)
    (e : M.length*(q*b) < M.length*(p*2^r) + t*k*2^r) :
    ∃ y, Realized (r+d*t) y ∧ q*y < p*2^(r+d*t) := by
  apply Classical.byContradiction;intro no
  apply Nat.not_lt_of_ge (drift h loss kp z ?_) e
  intro j a y l
  obtain ⟨u,f⟩ := Nat.exists_eq_add_of_le a
  apply Classical.byContradiction;intro n
  apply no
  rw [f]
  refine ⟨_,pad l u,?_⟩
  rw [Nat.pow_add,Nat.mul_comm (2^j),Nat.mul_left_comm,Nat.mul_left_comm p]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

/-- Every rational uniform bound on full covers is equivalent to
the corresponding affine inequality on all mixed covers. -/
theorem uniform (p q : Nat) :
    (∀ d y, Realized d y → p*2^d ≤ q*y) ↔
    (∀ d, ∀ S M : List (Box d), Mixed S M → p*2^d ≤ q*S.length + p*M.length) := by
  constructor
  · intro H d S M h
    apply Classical.byContradiction;intro n
    have a : Loss p q 1 S M := by unfold Loss;omega
    have z := drift (t:=M.length*(q*2)+1) h a (by decide)
      (trivial_cover 0) (fun j _ => H j)
    simp only [Nat.pow_zero,Nat.mul_one] at z
    omega
  · intro H d y l
    obtain ⟨L,w,rfl⟩ := l
    simpa using H d L [] (fun t => by rw [w];rfl)

/-- Starting at the doubled point already gives a polynomial-size
dimension certificate in the input counts. -/
theorem linear {k : Nat} (h : Mixed S M) (e : S.length + M.length + k ≤ 2^d)
    (kp : 0 < k) :
    ∃ y, Realized (d*(M.length/k+1)) y ∧ y < 2^(d*(M.length/k+1)) := by
  have a : Loss 1 1 k S M := by simpa [Loss] using e
  have u : M.length < (M.length/k+1)*k := by
    have := Nat.mod_add_div M.length k;have := Nat.mod_lt M.length kp
    rw [Nat.succ_mul,Nat.mul_comm];omega
  have z := below (t:=M.length/k+1) h a kp (trivial_cover 0) (by simp;omega)
  simpa using z

end Ternary.EmberLift
