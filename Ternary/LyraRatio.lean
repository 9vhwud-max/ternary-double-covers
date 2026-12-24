import Ternary.StepPrice

/-! All-rank endpoint rates. The integer condition avoids any reliance on real arithmetic. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

/-- The extremal three arguments are v, v or v+1, v or v+1. -/
def v (k : Nat) := (2*k+1)/3
def rem3 (k : Nat) := (2*k+1)%3
def den (k : Nat) := 3*v k + 3 - rem3 k

theorem decompose (k : Nat) : 3*v k + rem3 k = 2*k+1 ∧ rem3 k < 3 := by
  unfold v rem3; omega

theorem pos (k : Nat) : 0 < den k := by
  unfold den
  have := decompose k; omega

theorem chord (k : Nat) :
    8*(2*k+1)*den k = 72*v k*(v k+1) + 8*rem3 k*(3-rem3 k) := by
  have h := decompose k
  have t : den k + rem3 k = 3*v k + 3 := by unfold den; omega
  have s : 3-rem3 k + rem3 k = 3 := by omega
  grind

/-- All payments are in units of 1/(144 g). We keep the denominator
positive even at k=0, which has no active positions. -/
structure Scheme where
  g : Nat
  score : Nat → Nat
  admissible : ∀ k x, 0<x → x≤k →
    72*g*v k*(v k+1) ≤ score k / x * x * den k

def pay (s : Scheme) (k x : Nat) := s.score k / x

variable (s : Scheme) {k x : Nat}

private theorem weak (k : Nat) (p : 0<k) :
    (16*k+4)*den k ≤ 72*v k*(v k+1) := by
  have H := chord k
  have h := decompose k
  have : 4 ≤ den k := by
    have : 1 ≤ v k := by omega
    unfold den; omega
  have t : 8*rem3 k*(3-rem3 k) ≤ 16 := by
    rcases (show rem3 k = 0 ∨ rem3 k = 1 ∨ rem3 k = 2 by omega) with e|e|e <;> rw [e] <;> decide
  grind

private theorem strong (k : Nat) (p : 3≤k) :
    (16*k+6)*den k ≤ 72*v k*(v k+1) := by
  have H := chord k
  have h := decompose k
  have : 8 ≤ den k := by
    by_cases e : k=3
    · subst k; decide
    have : 3 ≤ v k := by omega
    unfold den; omega
  have t : 8*rem3 k*(3-rem3 k) ≤ 16 := by
    rcases (show rem3 k = 0 ∨ rem3 k = 1 ∨ rem3 k = 2 by omega) with e|e|e <;> rw [e] <;> decide
  grind

private theorem lower {r : Nat} (a : 0<x) (b : x≤k)
    (hr : r*den k ≤ 72*v k*(v k+1)) :
    r*s.g ≤ pay s k x*x := by
  have m := Nat.mul_le_mul_right s.g hr
  have n := s.admissible k x a b
  unfold pay
  apply Nat.le_of_mul_le_mul_right _ (pos k)
  grind

theorem weak_pay (a : 0<x) (b : x≤k) : (16*k+4)*s.g ≤ pay s k x*x :=
  lower s a b (weak k (by omega))

theorem strong_pay (a : 0<x) (b : x≤k) (c : 3≤k) : (16*k+6)*s.g ≤ pay s k x*x :=
  lower s a b (strong k c)

theorem floor (k : Nat) : 15*s.g*k ≤ s.score k := by
  by_cases e : 0<k
  · have m := weak_pay s e (Nat.le_refl k)
    have v : pay s k k*k ≤ s.score k := Nat.div_mul_le_self _ _
    grind
  · have : k=0 := by omega
    simp [this]

theorem share_floor (k x : Nat) (a : 0<x) (b : x≤k) : 15*s.g ≤ pay s k x := by
  exact (Nat.le_div_iff_mul_le a).mpr
    (Nat.le_trans (Nat.mul_le_mul_left (15*s.g) b) (floor s k))

end Ternary.Lyra
