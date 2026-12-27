import Ternary.MerganserBand

namespace Ternary.Merganser
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {b : Box d}
open Plover Loon

/-! The original leading coefficient in a sublinear rank interval. -/

section
def within (h : Nat) (b : Box d) := decide (gap d (2*pairs b) ≤ h)
def central (h : Nat) (L : List (Box d)) := L.filter (within h)

/-- At nonexceptional windows, filtering the entire list leaves
all marks unchanged, including their order. -/
theorem unchanged (h : Nat) (L : List (Box d)) :
    CoversAway L (central h L) (blur h L) := by
  intro v hv
  have he := (sharp hv).2
  have hf : (units L v).filter (within h) = units L v := by
    apply List.filter_eq_self.mpr
    intro b hb
    exact decide_eq_true (he b hb)
  rw [←hf]
  unfold central units
  simp only [List.filter_filter]
  apply List.filter_congr
  intro b _
  rw [Bool.and_comm]

theorem concentrated (cov : Double L) (h : Nat) {a : Nat} (ha : 1≤a) (hd : 4≤d) :
    12*alpha a*h^4*4^d ≤
      ((beta a+1)*d+Kiskadee.constant a)*(h^4*2^d*(central h L).length) +
      penalty a*d^3*(729*4^d+162*2^d*L.length) := by
  have := Nat.mul_le_mul_left (h^4) (robust cov (unchanged h L) hd ha)
  have := Nat.mul_le_mul_left (penalty a*d) (window_tail h L)
  grind

theorem absorb {p q H h t m : Nat} (hd : 0<d)
    (ht0 : 0<H) (ht1 : 0<t) (hw : H*t*d^3 ≤ h^4) {u : Nat} (hu : h^4*u ≤ t*d^2*4^d)
    (hs : (132*p+1)*4^d ≤ (132*q)*d*(2^d*m)+H*d*u) :
    p*2^d ≤ q*d*m := by
  have hz : H*d*u ≤ 4^d := by
    have hp : 0<h^4 := Nat.lt_of_lt_of_le
      (Nat.mul_pos (show 0<H*t from Nat.mul_pos ht0 ht1) (Nat.pow_pos hd)) hw
    have := Nat.mul_le_mul_left (H*d) hu
    have := Nat.mul_le_mul_right (4^d) hw
    apply Nat.le_of_mul_le_mul_left _ hp
    grind
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at hs hz
  apply Nat.le_of_mul_le_mul_left _ (show 0<132*2^d from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  grind

theorem strip {p q : Nat} (hp : p*131<q*3186) (c : Nat) :
    ∃ D K : Nat, ∀ {n h : Nat} {W : List (Box n)},
      D≤n → K*n^3≤h^4 → Double W → W.length ≤ c*2^n →
      p*2^n ≤ q*n*(central h W).length := by
  obtain ⟨D,H,hs⟩ := Loon.eventual (show (132*p+1)*131 < (132*q)*3186 by omega)
  refine ⟨D+1,(H+1)*(729+162*c),?_⟩
  intro n h W hd hw cov hm
  have he := hs (show D≤n by omega) cov (unchanged h W)
  apply absorb (show 0<n by omega) (show 0<H+1 by omega) (by omega) hw (bounded_tail h hm)
  have := Nat.mul_le_mul_right (n*census 1 1 (blur h W)) (Nat.le_succ H)
  grind
end

end Ternary.Merganser
