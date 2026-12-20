import Ternary.PairTheorem
import Ternary.RelaxPrice

/-! Combine overlapping fibre certificates with a common integer
capacity. No probabilistic or independence assumption is used. -/
namespace Ternary.Active.Refine.Cascade.Pack
open Chart Lower Relax
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d}
  {K H : Window d → Nat} {F : Fin n → Window d → Nat} {b : Nat}

structure Tile (L : List (Box d)) (K : Window d → Nat) : Prop where
  stay : Through L K
  price : Invoice L 33 32 K

theorem clean (cov : Double L) (five : size A = 5)
    (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ i, ¬A i → ∀ x u, K (put x i u) = K x) : Tile L K := by
  constructor
  · intro i x o _ u
    by_cases a : A i
    · have z (v) : K (put x i v) = 0 := by
        have n : Y L A (put x i v) ≠ 1 :=
          fun h => Y_eq.mp h ⟨i,a,by rw [field_self]; exact o⟩
        have := sub (put x i v)
        have := outside_odd (L:=L) (A:=A) (put x i v)
        omega
      have h := z (axis x i)
      rw [put_back] at h
      rw [z,h]
    exact fixed i a x u
  have := whole_cost cov (fun _ => Modular.five) five sub fixed
  unfold Invoice; omega

theorem paired (cov : Double L) (five : size A = 5)
    (ai : ¬A i) (aj : ¬A j) (ne : i ≠ j) (f : Pair.Frame L A H i j)
    (shield : Shield L A H) : Tile L (fun x => H x * Y L A x) := by
  refine ⟨?_,Pair.frame_price cov five shield ai aj ne f⟩
  intro k x o _ u
  by_cases a : A k
  · have b : active L A x = 1 := ite_eq_left ⟨k,a,o⟩
    have t : active L A (put x k u) = 1 := ite_eq_left ⟨k,a,by rw [field_self]; exact o⟩
    simp [Y,t,b]
  simp only [f.same k a]
  by_cases z : H x = 0
  · simp [z]
  rw [shield k a x z o]

/-- K is any nonnegative residual, including the unused slots in a
packing with integer denominator b. -/
def Covers (F : Fin n → Window d → Nat) (K : Window d → Nat) (b : Nat) :=
  ∀ x, (sumI (fun t => F t x)) + K x = b

theorem combine (tiles : ∀ t, Tile L (F t)) (cover : Covers F K b) :
    Through L K ∧
    33*(b*4^d) + 32*subtotal K (count L) ≤
      32*(b*(2^d*L.length)) + 33*census 1 1 K := by
  constructor
  · intro i x g z u
    have m := cover (put x i u)
    simp only [fun t => (tiles t).stay i x g z u] at m
    have := cover x
    omega
  have p := invoice_sum F (fun t => (tiles t).price)
  have v := congrArg (census 1 1) (funext cover)
  rw [census_add,census_const] at v
  change _ = b*4^d at v
  have h : subtotal (fun x => sumI (fun t => F t x)) (count L) + subtotal K (count L) =
      b*(2^d*L.length) := by
    unfold subtotal
    rw [←census_add]
    unfold Covers at cover
    simp only [←Nat.add_mul,cover,census_mul,census_count]
  unfold Invoice at p
  omega

theorem ledger (cov : Double L) (w : Five L)
    (tiles : ∀ t, Tile L (F t)) (cover : Covers F K b) :
    1089*(b*4^d) + 63*census 1 1 K + 64*subtotal K (diverse L) + 2112*subtotal K (Outer.high L) ≤
      1056*(b*(2^d*L.length)) + 576*subtotal K (lone L) := by
  obtain ⟨s,p⟩ := combine tiles cover
  have := burden cov w s
  omega

theorem budget (cov : Double L) (w : Five L) (pos : 0 < b)
    (tiles : ∀ t, Tile L (F t)) (cover : Covers F K b)
    (small : 576*subtotal K (lone L) ≤ 33*(b*4^d) + 63*census 1 1 K +
      64*subtotal K (diverse L) + 2112*subtotal K (Outer.high L)) : 2^d ≤ L.length := by
  have := ledger cov w tiles cover
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  apply Nat.le_of_mul_le_mul_left _ pos
  omega

theorem sparse (cov : Double L) (w : Five L) (pos : 0 < b)
    (tiles : ∀ t, Tile L (F t)) (cover : Covers F K b)
    (small : 43*census 1 1 K ≤ 11*(b*4^d)) : 2^d ≤ L.length := by
  obtain ⟨s,p⟩ := combine tiles cover
  have := local_cost cov w s
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  apply Nat.le_of_mul_le_mul_left _ pos
  omega

/-- Only the holes with a unique odd axis have to be exhausted.
Windows with several active blocks can be left in the remainder. -/
theorem lone_cover (cov : Double L) (w : Five L) (pos : 0 < b)
    (tiles : ∀ t, Tile L (F t)) (cover : Covers F K b)
    (exhaust : ∀ x, count L x = 0 → ¬Two L x → K x = 0) :
    33*2^d ≤ 32*L.length := by
  have l (x) : K x * lone L x = 0 := by
    by_cases z : count L x = 0
    · by_cases a : Two L x
      · simp [lone,a]
      simp [exhaust x z a]
    simp [lone,emptyAt,z]
  have e := ledger cov w tiles cover
  have z : subtotal K (lone L) = 0 := by rw [subtotal,funext l,census_const,Nat.zero_mul]
  rw [z] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d)]
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm b 33,Nat.mul_left_comm b 32]
  omega

/-- An alternative without any component size cap. The residual
holes must be served by a set meeting each component in at most four axes. -/
theorem narrow_remainder (cov : Double L) (pos : 0 < b)
    (tiles : ∀ t, Tile L (F t)) (cover : Covers F K b)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (eligible : ∀ x, K x ≠ 0 → count L x = 0 → ∃ i, A i ∧ field L i x % 2 = 1) :
    2^d ≤ L.length := by
  obtain ⟨s,p⟩ := combine tiles cover
  have := Outer.holes_four cov hw eligible (stable s _)
  have v : census 1 1 K ≤ b*4^d := by
    have q := congrArg (census 1 1) (funext cover)
    rw [census_add,census_const] at q
    change _ = b*4^d at q; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  apply Nat.le_of_mul_le_mul_left _ pos
  omega

end Ternary.Active.Refine.Cascade.Pack
