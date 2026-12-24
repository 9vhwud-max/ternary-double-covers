import Ternary.TiliaAtlas

/-! A sharp global full-line inequality, and the maximal number of boxes outside dimensions one and four. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

variable {d m t : Nat}

theorem Atlas.min (r : Atlas d m t) : 2 ≤ m := by
  induction r <;> omega

theorem Atlas.size_upper (r : Atlas d m t) :
    (d = 0 ∧ m = 2) ∨ m ≤ 2*d ∨ (m = 2*d+1 ∧ (d=1 ∨ d=4)) := by
  induction r with
  | point | triangle | affine | normal | idle => omega
  | join => omega

theorem Atlas.dense (r : Atlas d m t) (hd : 9 ≤ d) (large : 2*d ≤ m) :
    m = 2*d ∧ t + 2*d = d*2^d := by
  cases r with
  | point | triangle | affine => omega
  | normal n e => exact ⟨rfl,e⟩
  | idle e => have := e.size_upper;omega
  | join _ _ p q => have := p.size_upper;have := q.size_upper;omega

theorem combine {j k m n t u b c p q : Nat}
    (h : b+c ≤ p) (e : q+2=m+n)
    (a : 2*t + 2*2^j ≤ (m+b)*2^j)
    (z : 2*u + 2*2^k ≤ (n+c)*2^k) :
    2*(2^k*t+2^j*u) + 2*2^(j+k) ≤ (q+p)*2^(j+k) := by
  rw [Nat.pow_add]
  have x := Nat.mul_le_mul_left (2^k) a
  have y := Nat.mul_le_mul_left (2^j) z
  have v := Nat.mul_le_mul_right (2^j*2^k)
    (show m+b+(n+c) ≤ q+p+2 by omega)
  grind

theorem Atlas.sharp (r : Atlas d m t) :
    14*t + 18*2^d ≤ 9*(2^d*m) := by
  induction r with
  | point | triangle | affine => decide
  | @normal d t n e =>
    rcases (show d=3 ∨ d=4 ∨ 5≤d by omega) with u|u|u
    · subst d;omega
    · subst d;omega
    · have := Nat.mul_le_mul_right (2^d) u
      rw [Nat.mul_comm (2^d),Nat.mul_assoc 2]
      omega
  | @idle d m t _ ih =>
    rw [Nat.pow_succ];grind
  | @join j k m n t u _ _ a b ih ig =>
    have h : m+n-2+2=m+n := by have := a.min;omega
    have x := Nat.mul_le_mul_left (2^k) ih
    have y := Nat.mul_le_mul_left (2^j) ig
    have z := congrArg (fun s => 2^j*2^k*s) h
    rw [Nat.pow_add]
    grind

theorem line_bound (h : Valid I L) (nd : I.Nodup) (ne : 0 < L.length) :
    14*supportLines I L + 18*2^I.length ≤ 9*(2^I.length*L.length) := by
  rw [supportLines_eq h nd];exact (spectrum h nd ne).sharp

theorem box_bound (h : Valid I L) (nd : I.Nodup) (n : 5 ≤ I.length) :
    L.length ≤ 2*I.length := by
  by_cases e : 0 < L.length
  · have := (spectrum h nd e).size_upper;omega
  · omega

end Ternary.Tilia
