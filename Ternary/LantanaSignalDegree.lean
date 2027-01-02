import Ternary.LantanaSignalSignal

/-! Keep the same upper estimate after shortening the leading row. -/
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

theorem short_signal (n : Nat) :
    2^(2*(n+1)+4)*degreeAt 2 n ≤ 2^(5*2^(n+1)) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (degree_le (by decide) n)) (binary_signal (n+1))

end Ternary.LantanaSignal
