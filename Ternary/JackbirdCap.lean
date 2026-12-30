import Ternary.CinereousBands

/-! Converting one interval of prices to a square bound. -/
namespace Ternary.Jackbird
open Cycle Lift
set_option maxHeartbeats 6520000
set_option maxRecDepth 6526

open Browncap Meadowpipit Cinereous

def Envelope (n : Nat) : Prop :=
  ∃ e : Nat, Realized n (2^n+e) ∧ n*e*e ≤ 15625*2^n*2^n

theorem cap {K x c n : Nat} (k : 0 < K)
    (a : AtMost (2*K) x n) (b : n ≤ c*K*K) (q : c*x*x ≤ 16000000) :
    Envelope n := by
  obtain ⟨e,f,p⟩ := a
  refine ⟨e,f,?_⟩
  have z : 0 < 16*(2*K) := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos z z)
  calc
    _ = (16*(2*K))*(16*(2*K))*(n*e*e) := rfl
    _ ≤ (16*(2*K))*(16*(2*K))*(c*K*K*e*e) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b))
    _ = c*K*K*(16*(2*K)*e*(16*(2*K)*e)) := by grind
    _ ≤ c*K*K*(x*2^n*(x*2^n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul p p)
    _ = c*x*x*(K*K*2^n*2^n) := by grind
    _ ≤ 16000000*(K*K*2^n*2^n) := Nat.mul_le_mul_right _ q
    _ = _ := by grind

theorem small {n : Nat} (b : n ≤ 5516) : Envelope n :=
  ⟨_,doubled n,Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show n≤15625 by omega))⟩

end Ternary.Jackbird
