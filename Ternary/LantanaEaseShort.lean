import Ternary.LantanaEaseThreshold

/-! Save leading positions without changing any of the inside widths. -/
namespace Ternary.LantanaEase
open Cycle Lift
set_option maxHeartbeats 19910000
set_option maxRecDepth 19916

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon

def short (c n : Nat) := (LantanaRatio.loadAt c n+1)::plan c n

theorem short_enough (hc : 2≤c) (n : Nat) : enough c (short c n) 1 0 := by
  have h := load_large hc n
  apply threshold (plan_gate hc n) (by omega)
  rw [plan_length]
  exact Nat.lt_succ_self _

theorem short_length (c n : Nat) : (short c n).length=n+1 := by
  rw [short,List.length_cons,plan_length]

end Ternary.LantanaEase
