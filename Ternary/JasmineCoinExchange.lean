import Ternary.JasmineCoinPayment

/-! A one-sided deviation earns an exponential multiplier. -/
namespace Ternary.JasmineCoin
open Cycle Lift
set_option maxHeartbeats 18910000
set_option maxRecDepth 18916

variable {a b k r s j l : Nat}
open JasmineSeed
open JasmineBase
open JasmineBlock
open JasminePower
theorem exchange {p q : Nat} (h : 0<r) (u : q+r*k≤p) :
    2^k*((r+1)*r)^(p+q)≤coin r p q := by
  have hh : q≤p := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
  have step := forward (k:=k) (s:=d) h (by omega)
  rw [coin,Nat.pow_add,Nat.pow_add,Nat.mul_pow,Nat.mul_pow,Nat.pow_add]
  simp only [←Nat.pow_mul, Nat.two_mul,Nat.pow_add] at *
  have := Nat.mul_le_mul_right ((r+1)^q*(r+1)^q*(r+1)^d*r^q*r^q) step
  grind

end Ternary.JasmineCoin
