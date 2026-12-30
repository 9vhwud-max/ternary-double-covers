import Ternary.JackbirdCap

/-! A realized upper bound with inverse square root relative error. -/
namespace Ternary.Jackbird
open Cycle Lift
set_option maxHeartbeats 6520000
set_option maxRecDepth 6526

open Browncap Meadowpipit Cinereous

theorem window {K n : Nat} (k : 0<K) (v : Stages K)
    (l : 1379*K*K ≤ n) (u : n ≤ 5516*K*K) : Envelope n := by
  by_cases e0 : n ≤ 1970*K*K
  · exact cap k (v.a n l) e0 (by decide)
  by_cases e1 : n ≤ 2561*K*K
  · exact cap k (v.b n (by omega)) e1 (by decide)
  by_cases e2 : n ≤ 3152*K*K
  · exact cap k (v.c n (by omega)) e2 (by decide)
  by_cases e3 : n ≤ 3743*K*K
  · exact cap k (v.d n (by omega)) e3 (by decide)
  by_cases e4 : n ≤ 4334*K*K
  · exact cap k (v.e n (by omega)) e4 (by decide)
  by_cases e5 : n ≤ 4925*K*K
  · exact cap k (v.f n (by omega)) e5 (by decide)
  exact cap k (v.g n (by omega)) u (by decide)

theorem bound (n : Nat) : Envelope n := by
  rcases locate n with s|⟨j,a,b⟩
  · exact small s
  · exact window (Nat.pow_pos (by decide)) (stages j) a b

/-- In particular the relative overhead is at most 125 divided by the
    square root of the dimension for every positive dimension. -/
theorem sqrt_upper (n : Nat) :
    ∃ e : Nat, Realized n (2^n+e) ∧ n*e^2 ≤ 125^2*4^n := by
  obtain ⟨e,f,p⟩ := bound n
  refine ⟨e,f,?_⟩
  rw [Nat.pow_two e, ←Nat.mul_assoc n,
      show 4^n = 2^n*2^n from Nat.mul_pow 2 2 n,←Nat.mul_assoc (125^2)]
  exact p

end Ternary.Jackbird
