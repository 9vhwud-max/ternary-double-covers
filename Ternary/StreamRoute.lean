import Ternary.StreamMarks

/-! Integer routing on all ranks. Before rank r the remaining weight
depends only on fields of strictly earlier ranks. Thus physical pair
marks can be sent even along lines that leave the original island. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {r n : Nat}

noncomputable def left (L : List (Box d)) : Nat → Window d → Nat
  | 0, _ => 1
  | r+1, x => left L r x * (3 - quota L r x)

theorem constant (o : field L i x % 2 = 1) (e : r ≤ rank L i) (v : Cut) :
    left L r (put x i v) = left L r x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [left,left,invariant o (show r < rank L i from e),ih (by omega)]

noncomputable def endRank (L : List (Box d)) : Nat := sumI (rank L) + 1

theorem exhaust (cov : Double L) (z : count L x = 0) :
    left L (endRank L) x = 0 := by
  obtain ⟨i,v,o⟩ := Cascade.starred cov z
  have e : ∀ n, rank L i < n → left L n x = 0 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro h
      rw [left]
      by_cases b : rank L i = n
      · have a : Star L n x := ⟨i,b,o,v⟩
        simp [quota,a]
      rw [ih (by omega),Nat.zero_mul]
  exact e _ (Nat.lt_succ_of_le (sumI_ge _ i))

noncomputable def atHole (L : List (Box d)) (r : Nat) (x : Window d) :=
  emptyAt L x * sumI (fun i => allAt i (bill L r i) x)

noncomputable def toward (L : List (Box d)) (K : Window d → Nat) (r : Nat)
    (x : Window d) :=
  sumI (fun i => bill L r i x * allAt i (fun y => K y * emptyAt L y) x)

noncomputable def receipt (L : List (Box d)) : Nat → Window d → Nat
  | 0, _ => 0
  | r+1, x => 3 * receipt L r x + left L r x * atHole L r x

noncomputable def sent (L : List (Box d)) (K : Window d → Nat) : Nat → Window d → Nat
  | 0, _ => 0
  | r+1, x => 3 * sent L K r x + left L r x * toward L K r x

theorem received (cov : Double L) (x : Window d) (n : Nat) :
    2 * 3^n * emptyAt L x ≤ receipt L n x + 2 * left L n x * emptyAt L x := by
  induction n with
  | zero => simp [receipt,left]
  | succ n ih =>
    have q : 2 * quota L n x * emptyAt L x ≤ atHole L n x := by
      by_cases z : count L x = 0
      · simpa [atHole,emptyAt,z] using charge cov x n
      simp [atHole,emptyAt,z]
    have a := Nat.mul_le_mul_left (left L n x) q
    have id : left L n x * (2 * quota L n x * emptyAt L x) +
        2 * left L (n+1) x * emptyAt L x = 3 * (2 * left L n x * emptyAt L x) := by
      rw [left]
      calc
        _ = (2 * left L n x * emptyAt L x) * quota L n x +
          (2 * left L n x * emptyAt L x) * (3 - quota L n x) := by ac_rfl
        _ = _ := by rw [←Nat.mul_add,Nat.add_sub_of_le (quota_le L n x),Nat.mul_comm]
    rw [receipt,show 2 * 3^(n+1) * emptyAt L x = 3 * (2 * 3^n * emptyAt L x) by
      rw [Nat.pow_succ]; ac_rfl]
    omega

theorem full (cov : Double L) (x : Window d) :
    2 * 3^(endRank L) * emptyAt L x ≤ receipt L (endRank L) x := by
  have h := received cov x (endRank L)
  by_cases z : count L x = 0
  · simpa only [exhaust cov z,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using h
  simp [emptyAt,z]

private theorem move (K : Window d → Nat) (L : List (Box d)) (r : Nat) (i : Fin d) :
    census 1 1 (fun x => K x * (left L r x * (emptyAt L x * allAt i (bill L r i) x))) =
    census 1 1 (fun x => left L r x * (bill L r i x * allAt i (fun y => K y * emptyAt L y) x)) := by
  let g x := K x * emptyAt L x
  let f x := left L r x * bill L r i x
  have a (x) : K x * (left L r x * (emptyAt L x * allAt i (bill L r i) x)) =
      g x * allAt i f x := by
    by_cases p : Uses L r i x
    · have eq := constant p.2.1 (Nat.le_of_eq p.1.symm)
      have h : allAt i f x = left L r x * allAt i (bill L r i) x := by
        simp only [f,allAt,sum4,sum3,eq,Nat.mul_add]
      rw [h]; unfold g; ac_rfl
    simp [allAt,sum4,sum3,f,bill,uses_move,p]
  rw [funext a,line_swap]
  simp only [g,f,Nat.mul_assoc]

theorem transaction (K : Window d → Nat) (L : List (Box d)) (n : Nat) :
    subtotal K (receipt L n) = census 1 1 (sent L K n) := by
  induction n with
  | zero => simp [subtotal,receipt,sent]
  | succ n ih =>
    have h := congrArg sumI (funext (move K L n))
    rw [←census_sumI 1 1 (fun i x => K x * (left L n x *
      (emptyAt L x * allAt i (bill L n i) x))),
      ←census_sumI 1 1 (fun i x => left L n x *
      (bill L n i x * allAt i (fun y => K y * emptyAt L y) x))] at h
    simp only [sumI_mul] at h
    rw [show sent L K (n+1) = fun x => 3 * sent L K n x + left L n x * toward L K n x from rfl,
      census_add,census_mul,←ih]
    simp only [subtotal,receipt,atHole,toward,Nat.mul_add,Nat.mul_left_comm _ 3,
      census_add,census_mul,h]

theorem invoice (cov : Double L) (K : Window d → Nat) :
    2 * 3^(endRank L) * subtotal K (emptyAt L) ≤ census 1 1 (sent L K (endRank L)) := by
  rw [←transaction]
  have h := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (full cov x))
  simpa only [subtotal,Nat.mul_left_comm _ (2 * 3^(endRank L)),census_mul] using h

end Ternary.Active.Refine.Stream
