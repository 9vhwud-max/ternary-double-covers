import Ternary.StreamSupport
import Ternary.CrossCenterResult

/-! Give each window of an island an axis along which to look for other
carriers. The other three positions form the donor set, with multiplicity.
No decomposition into disjoint translates and no fixed rank are required. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {r n : Nat}

variable {K W : Window d → Nat} {a : Window d}

def Lost (L : List (Box d)) (K : Window d → Nat) :=
  subtotal K (count L) < census 1 1 K

def CoversLoss (L : List (Box d)) (W : Window d → Nat) (k : Nat) :=
  ∀ K a i, Island L K a i → Lost L K → ∀ x, K x ≠ 0 → W x = k

private theorem stable_walk (cl : ClosedOn L W) (p : Walk L a x) : W x = W a := by
  induction p with
  | here => rfl
  | step _ h v ih => exact (cl _ _ h v).trans ih

theorem outside_credit (cov : Double L) (cl : ClosedOn L W)
    (zero : CoversLoss L W 0) :
    census 1 1 W ≤ subtotal W (count L) := by
  apply Nat.le_of_not_lt; intro bad
  obtain ⟨K,b,c,h,p⟩ := minimal (fun x => W x * count L x) W bad L
  obtain ⟨a,m,z,u⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 ∧ W a ≠ 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt h; apply census_mono; intro x
    by_cases m : K x = 0
    · simp [m]
    by_cases t : W x = 0
    · simp [t]
    have nz : count L x ≠ 0 := fun e => no ⟨x,m,e,t⟩
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨i,v⟩ := live_at cov z
  have fixed (x) (n : K x ≠ 0) := (fixed_outside v (p a x m n)).1
  have s : Island L K a i := ⟨b,c,by have := b a; omega,z,v,fun x => p a x m,
    fixed,size_bound _ _ _ b fixed⟩
  have eq (x) : K x * W x = W a * K x := by
    by_cases n : K x = 0
    · simp [n]
    rw [stable_walk cl (p a x m n),Nat.mul_comm]
  have e (x) : K x * (W x * count L x) = W a * (K x * count L x) := by
    rw [←Nat.mul_assoc,eq,Nat.mul_assoc]
  rw [funext e,funext eq,census_mul,census_mul] at h
  exact u (zero K a i s (Nat.lt_of_mul_lt_mul_left h) a m)

theorem funded_union (cov : Double L) (cl : ClosedOn L W)
    {k : Nat} (pos : 0 < k) (bound : ∀ x, W x ≤ k) (full : CoversLoss L W k)
    (ok : census 1 1 W ≤ subtotal W (count L)) :
    2^d ≤ L.length := by
  let R x := k - W x
  have rc : ClosedOn L R := fun x i p v => by simp [R,cl x i p v]
  have rz : CoversLoss L R 0 := fun D a i s b x m => by simp [R,full D a i s b x m]
  have t := Nat.add_le_add (outside_credit cov rc rz) ok
  have e (x) : R x + W x = k := Nat.sub_add_cancel (bound x)
  have g (x) : R x * count L x + W x * count L x = k * count L x := by
    rw [←Nat.add_mul,e]
  unfold subtotal at t
  rw [←census_add,←census_add,funext e,funext g,census_const,census_mul,census_count] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  exact Nat.le_of_mul_le_mul_left t pos

abbrev Orders (d : Nat) := Fin d → Window d → Nat

def anchors (M : Orders d) (x : Window d) := sumI (fun i => M i x)

def lifted (M : Orders d) (x : Window d) := sumI (fun i => allAt i (M i) x)

def stock (L : List (Box d)) (M : Orders d) :=
  sumI (fun i => subtotal (M i) (fun x => (Foot.carriers L i x).length))

def bundle (M : Orders d) (k : Nat) (x : Window d) := k * anchors M x + lifted M x

theorem lift_size (M : Orders d) :
    census 1 1 (lifted M) = 4 * census 1 1 (anchors M) := by
  unfold lifted anchors
  rw [census_sumI 1 1 (fun i x => allAt i (M i) x),census_sumI 1 1 M]
  simp only [average,sumI_mul]

theorem lift_mass (L : List (Box d)) (M : Orders d) :
    subtotal (lifted M) (count L) = 2 * stock L M := by
  let P i x := count L x * allAt i (M i) x
  have e (x) : lifted M x * count L x = sumI (fun i => P i x) := by
    unfold lifted P; rw [sumI_mul,Nat.mul_comm]
  have row (i) : census 1 1 (P i) =
      2 * subtotal (M i) (fun x => (Foot.carriers L i x).length) := by
    unfold P subtotal
    rw [line_swap]
    simp only [Foot.carrier_sum,Nat.mul_left_comm (M i _) 2,census_mul]
  unfold subtotal stock
  rw [funext e,census_sumI 1 1 P,funext row,sumI_mul]

theorem balanced (L : List (Box d)) (M : Orders d) (k : Nat) :
    census 1 1 (bundle M k) ≤ subtotal (bundle M k) (count L) ↔
    (k+4)*census 1 1 (anchors M) ≤ k*subtotal (anchors M) (count L) + 2*stock L M := by
  have e : subtotal (bundle M k) (count L) =
      k*subtotal (anchors M) (count L) + subtotal (lifted M) (count L) := by
    simp only [subtotal,bundle,Nat.add_mul,Nat.mul_assoc,census_add,census_mul]
  rw [e,lift_mass]
  unfold bundle
  rw [census_add,census_mul,lift_size,Nat.add_mul]

/-- Apply to overlapping families. All donor windows have the same
multiplicity cap and every deficient island must be covered to the cap. -/
theorem transfer (cov : Double L) (M : Orders d) (k b : Nat) (pos : 0 < b)
    (cl : ClosedOn L (bundle M k)) (bound : ∀ x, bundle M k x ≤ b)
    (full : CoversLoss L (bundle M k) b)
    (pay : (k+4)*census 1 1 (anchors M) ≤
      k*subtotal (anchors M) (count L) + 2*stock L M) :
    2^d ≤ L.length :=
  funded_union cov cl pos bound full ((balanced L M k).mpr pay)

/-- Under the size bound test only the complete five-direction islands.
The cover condition here does not even require testing their deficits. -/
theorem complete_only (cov : Double L) (w : Five L) (M : Orders d) (k b : Nat)
    (pos : 0 < b) (cl : ClosedOn L (bundle M k)) (bound : ∀ x, bundle M k x ≤ b)
    (full : ∀ K a i, Island L K a i → Cascade.Crossing.width L K = 5 →
      (∀ j l, Cascade.Crossing.Used L K j → Cascade.Crossing.Used L K l →
        j ≠ l → changes L j l) → ∀ x, K x ≠ 0 → bundle M k x = b)
    (pay : (k+4)*census 1 1 (anchors M) ≤
      k*subtotal (anchors M) (count L) + 2*stock L M) :
    2^d ≤ L.length := by
  refine transfer cov M k b pos cl bound ?_ pay
  intro K a i s n
  have u := Nat.le_trans (Cascade.Crossing.width_bound s) (w i)
  exact full K a i s (Nat.le_antisymm u (Cascade.Crossing.at_least_five cov s n))
    (fun _ _ p q ne => Cascade.Crossing.complete cov s u n p q ne)

end Ternary.Active.Refine.Stream
