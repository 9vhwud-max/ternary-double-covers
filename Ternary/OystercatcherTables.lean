import Ternary.OystercatcherSize

namespace Ternary.Oystercatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Projection
variable {d n a b : Nat} {L E R S : List (Box d)} {p : Query d}

/-! Rational dual certificate for binary signatures. -/

section
def dual (t : Tilt n) (q : Probe) (z : Cut) :=
  if q.isSome then (if q=some z then t.v else t.u) else 1
def common (t : Tilt n) (q : Probe) := if q.isSome then t.u*t.v else 1

theorem dual_sum (t : Tilt n) (q : Probe) :
    Projection.four (dual t q) = if q.isSome then t.v+3*t.u else 4 := by
  cases q with
  | none => rfl
  | some z =>
    cases z with
    | none => simp [Projection.four,dual]; omega
    | some i =>
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
        simp [Projection.four,dual,show (0:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,
          show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide,
          show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> omega

theorem neutral (k n : Nat) : (12*k)^(n+1)*2^n * 4^(n+1) =
    (6*k)^n*(3*k)*16^(n+1) := by
  rw [Nat.pow_succ,Nat.pow_succ 4,Nat.pow_succ 16,show 12*k=6*k*2 by omega,
    Nat.mul_pow,show (16:Nat)^n = 2^n*2^n*4^n by rw [←Nat.mul_pow,←Nat.mul_pow]]
  grind

def inverse (t : Tilt n) (hv : 0<t.v)
    (he : a*((12*t.k)^(n+1)*2^n)*(t.v+3*t.u)^(n+1) ≤ b*(16*(t.u*t.v))^(n+1)) :
    Reverse t.test a b where
  V := dual t
  J := common t
  positive := by intro q; rw [dual_sum]; split <;> omega
  support := by
    intro q z
    change common t q ≤ t.W q z * dual t q z
    unfold common Tilt.W dual
    split
    · split <;> first | exact Nat.le_refl _ | exact Nat.le_of_eq (Nat.mul_comm _ _)
    · decide
  price := by
    intro q
    rw [dual_sum]
    change _ * ((12*t.k)^(n+1)*2^n) * _ ≤ _ * (t.D q * _)
    unfold Tilt.D common
    split
    · simpa using he
    · simpa using Nat.le_of_eq (neutral t.k n)

set_option exponentiation.threshold 2048

def table : Tilt 256 :=
  ⟨1000000000,5983732349,6016267651,5983795561,5990541351,
    by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

def verified : Reverse table.test 12401 10000 :=
  inverse table (by decide) (by decide +kernel)

theorem signatures (hr : Represents p E S) :
    12401^size p * (2^d)^256 * census 1 1 (Loon.touch E)^514 ≤
      10000^size p * E.length^256 * S.length * (4^d)^514 :=
  incidence verified (by decide) (by decide) hr (touch_seen E)
end

end Ternary.Oystercatcher
