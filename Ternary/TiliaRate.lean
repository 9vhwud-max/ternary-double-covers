import Ternary.TiliaResidue

/-! Additivity of the slacks forces the dimension constraint in the equality cases. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {j k d m n t u x y : Nat}

theorem RateBound.join (l : 2 ≤ m) (r : 2 ≤ n) (p : RateBound j m t)
    (q : RateBound k n u) : RateBound (j+k) (m+n-2) (2^k*t+2^j*u) := by
  have w : m+n-2-2 = m-2+(n-2) := by omega
  have v := fee_sum (m-2) (n-2)
  rw [←w] at v
  have a := Nat.mul_le_mul_right (2^k) p.1
  have b := Nat.mul_le_mul_right (2^j) q.1
  have c := Nat.mul_le_mul_right (2^j*2^k) v.1
  have z := congrArg (fun a => a*2^j*2^k) (show m+n-2+2=m+n by omega)
  unfold RateBound Rate
  rw [Nat.pow_add]
  constructor
  · grind
  intro f
  have e : Rate j m t := by
    unfold Rate
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
    grind
  have g : Rate k n u := by
    unfold Rate
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j)
    grind
  have h : fee (m+n-2-2) = fee (m-2) + fee (n-2) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.two_pow_pos j) (Nat.two_pow_pos k))
    grind
  exact Nat.le_trans (v.2 h) (Nat.add_le_add (p.2 e) (q.2 g))

theorem Atlas.rate (r : Atlas d m t) : RateBound d m t := by
  induction r with
  | point | triangle | affine => unfold RateBound Rate;decide +kernel
  | normal h e => exact baseRate h e
  | @idle d m t r ih =>
    rcases ih with ⟨b,h⟩
    unfold RateBound Rate
    rw [Nat.pow_succ]
    constructor
    · grind
    intro v
    have : Rate d m t := by unfold Rate;grind
    exact Nat.le.step (h this)
  | join _ _ a b ih ig => exact ih.join a.min b.min ig

open Elm CometCore

theorem corrected {G : List (Box d)} (p : Pure G) (h : Twice G) (ne : 0 < G.length) :
    28*CometCore.bill G + (36+fee (G.length-2))*2^d ≤ 32*G.length*2^d ∧
    (28*CometCore.bill G + (36+fee (G.length-2))*2^d = 32*G.length*2^d →
     need (G.length-2) ≤ d) := by
  obtain ⟨t,a,u⟩ := profile p h ne
  obtain ⟨b,f⟩ := a.rate
  constructor
  · grind
  intro e
  exact f (by unfold Rate;grind)

end Ternary.Tilia
