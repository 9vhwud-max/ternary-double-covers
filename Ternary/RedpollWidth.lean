import Ternary.RedpollLayers

namespace Ternary.Redpoll
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d : Nat} {L : List (Box d)} {v : Window d} {U Z : Weight d}
open Loon Parula Merganser
variable {p q h c : Nat}

/-! A strip of natural width retains the full asymptotic price. -/

section
theorem veil_size (h : Nat) (hd : 0<d) (hm : d*L.length≤c*2^d) :
    h^4*census 1 1 (veil h L) ≤ (27+18*c)*d^2*4^d := by
  have ht := both_moments h L
  have hs := Nat.mul_le_mul_right (3*d^2*2^d*L.length) (show 1+5*d≤6*d by omega)
  have := Nat.mul_le_mul_left (18*d^2*2^d) hm
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at ht ⊢
  grind

theorem afford {j : Nat} (hd : 0<d) (hm : d*L.length≤c*2^d)
    (hw : (j+1)*(27+18*c)*d^2≤h^4) :
    j*census 1 1 (veil h L) ≤ 4^d := by
  have hp : 0<h^4 := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos hd)) hw
  apply Nat.le_of_mul_le_mul_left _ hp
  have := Nat.mul_le_mul_left j (veil_size h hd hm)
  have := Nat.mul_le_mul_right (4^d) hw
  have := Nat.zero_le ((27+18*c)*d^2*4^d)
  grind

/-- Keep the coefficient in a square-root rank strip, on the
scale of bounded d times normalized cost. -/
theorem strip (hp : p*131<q*3186) (c : Nat) :
    ∃ D K : Nat, ∀ {n w : Nat} {X : List (Box n)},
      D≤n → K*n^2≤w^4 → Double X → n*X.length ≤ c*2^n →
      p*2^n ≤ q*n*(central (3*w+4) X).length := by
  obtain ⟨D,H,hh⟩ := Parula.deletion (show (132*p+1)*131 < (132*q)*3186 by omega)
  refine ⟨D+1,(H+1)*(27+18*c),?_⟩
  intro n w X hd hw cov hm
  have hv := hh (show D≤n by omega) cov (unchanged (3*w+4) X) (guarded w X)
  have he := afford (show 0<n by omega) hm hw
  rw [show 4^n=2^n*2^n by rw [←Nat.mul_pow]] at hv he
  apply Nat.le_of_mul_le_mul_left _
    (show 0<132*2^n from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  grind
end

end Ternary.Redpoll
