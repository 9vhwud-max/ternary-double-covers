import Ternary.LantanaWholeBound

/-! Read the binary normalizer as one power of two. -/
namespace Ternary.LantanaSignal
open Cycle Lift
set_option maxHeartbeats 19940000
set_option maxRecDepth 19946

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase
open LantanaChain
open LantanaWhole

theorem binary_signal (n : Nat) :
    2^(2*n+4)*(2*ratio 2 n)≤2^(5*2^n) := by
  have h := potential_bound 2 n (by decide)
  rw [Nat.pow_mul 2 5]
  unfold potential at h
  rw [Nat.mul_left_comm]
  rw [←Nat.mul_assoc]
  exact h

end Ternary.LantanaSignal
