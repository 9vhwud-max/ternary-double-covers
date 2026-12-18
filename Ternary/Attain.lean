import Ternary.PriceLimit
import Ternary.Envelope

/-!
# Matching certificates for the layer relaxation

Represent a product weighting as a price sequence on layers. A factor
`2^d` is included in all prices to avoid division in the common cap.
-/
namespace Ternary.Chart.Relax

private theorem twice (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind

/-- The diagonal case is a square. The off-diagonal correction can
be positive only if `L > 5*q`, when the same square absorbs it. -/
private theorem local_price (L k r q : Nat) (hq : q ≤ r) (hr : r ≤ k) :
    36*L*(4*q+6*r)+360*(q*(2*k+1)) ≤ 30*(L+1+2*k)^2+360*(q*(3*r)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hq
  by_cases h : L ≤ 5*q
  · have := Nat.mul_le_mul_right m h
    have := twice (L+1+2*k) (6*q)
    grind
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show 5*q ≤ L by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
    have := twice w (2*m)
    grind

private def layer (d P Q t : Nat) :=
  if t ≤ d then P^t*Q^(d-t) else 0

private theorem next_layer (d P Q t : Nat) :
    Q*layer d P Q (t+1) ≤ P*layer d P Q t := by
  by_cases h : t+1 ≤ d
  · simp only [layer, h, show t ≤ d by omega, ite_true]
    rw [show d-t=d-(t+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)
  · simp [layer,h]

private theorem expand (d P Q c n t : Nat) (ht : t+n ≤ d) :
    costWeight n (fun j => c*layer d P Q j) t =
      c*P^t*Q^(d-(t+n))*(P+Q)^n ∧
    allWeight n (fun j => c*layer d P Q j) t =
      c*P^t*Q^(d-(t+n))*(P+3*Q)^n := by
  induction n generalizing t with
  | zero =>
    simp only [costWeight,allWeight,layer,show t ≤ d by omega,ite_true]
    simp [Nat.mul_assoc]
  | succ n ih =>
    obtain ⟨ca,aa⟩ := ih (t+1) (by omega)
    obtain ⟨cb,ab⟩ := ih t (by omega)
    rw [costWeight,allWeight,ca,cb,aa,ab,
      show t+1+n=t+(n+1) by omega, show d-(t+n)=d-(t+(n+1))+1 by omega]
    simp only [Nat.pow_succ]
    constructor <;> grind

private def geometric (d P Q : Nat) : Majorant d where
  F t := 2^d*36*(d+1)*Q*layer d P Q t
  M t := 2^d*360*P*layer d P Q t
  K k t := 2^d*30*(36*(d+1)*Q + P*(d+2+2*k)^2)*layer d P Q t
  localCap t k r q _ _ hq hr := by
    have h := Nat.mul_le_mul_left (2^d*P*layer d P Q t) (local_price (d+1) k r q hq hr)
    have e := Nat.mul_le_mul_left (2^d*36*(d+1)*(4*q+6*r)) (next_layer d P Q t)
    grind

theorem attain {d b : Nat} (h : (b-1)*(2*d+27) < 36*2^d) :
    Nonempty (Certificate d b) := by
  let P := d+12
  let Q := d+8
  refine ⟨{ toMajorant := geometric d P Q
            a := 0
            cap := 30*2*(d+1)*Q*(2*d+27)*(P+3*Q)^d
            boxCap := ?_
            strict := ?_ }⟩
  · intro k hk
    let H := 36*(d+1)*Q + P*(d+2+2*k)^2
    change 2^k*(0 + costWeight (d-k) (fun j => 2^d*30*H*layer d P Q j) 0) ≤ _
    rw [(expand d P Q (2^d*30*H) (d-k) 0 (by omega)).1,
      show d-(0+(d-k))=k by omega, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    have he : 2^d*H*((2*Q)^k*(P+Q)^(d-k)) ≤
        2*(d+1)*Q*(2*d+27)*(P+3*Q)^d := Envelope.weight_bound hk
    rw [Nat.mul_pow] at he
    have := Nat.mul_le_mul_left 30 he
    grind
  · simp only [geometric, Nat.zero_mul, Nat.zero_add, ← Nat.mul_assoc]
    rw [(expand d P Q (60*2^d*36*(d+1)*Q) d 0 (by omega)).2,
      Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.pow_zero]
    have hp : 0 < 60*(d+1)*Q*(P+3*Q)^d :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by unfold Q; omega))
        (Nat.pow_pos (by unfold P; omega))
    have := Nat.mul_lt_mul_of_pos_left h hp
    grind

end Ternary.Chart.Relax
